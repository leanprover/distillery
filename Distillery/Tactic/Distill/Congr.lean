module

public import Distillery.Tactic.Distill.Command
public meta import Distillery.Tactic.Distill.Command

/-!
# The `distill_congr` command

`distill_congr n t` declares the theorem `n`, a `PureRefinement` rule that abstracts an application
of a function to the same application on the abstract values. The term `t` is a function
`fun a₁ … aₙ => e` with `1 ≤ n`. It is written with `fun`, with `·`, or as a constant `c`, which
stands for the function of the explicit arguments of `c`. The binders `a₁ … aₙ` are the abstracted
positions. For example, `@[distill_pure] distill_congr abs_ushiftRight (BitVec.ushiftRight · k)`
with `variable {w k : Nat}` declares

```
@[distill_pure] theorem abs_ushiftRight {w k : Nat} {a₁ x₁ : BitVec w} {P₁ : Prop}
    (h₁ : PureRefinement a₁ x₁ P₁ Eq) :
    PureRefinement (a₁.ushiftRight k) (x₁.ushiftRight k) P₁ Eq
```

In general, the rule takes the premises `hᵢ : PureRefinement aᵢ xᵢ Pᵢ Rᵢ` and concludes
`PureRefinement e[a] e[x] (P₁ ∧ … ∧ Pₙ) R`. The variables of `t` other than `a₁ … aₙ`, such as `k`
and `w` above, are implicit parameters of the rule. For a constant `c`, the implicit and instance
arguments of `c` are such parameters too. The head of `e` is a constant, and `t` has no holes.

* `distill_congr n t` relates every argument and the result by `Eq`.
* `distill_congr n t : R₁ → … → Rₙ → R := h` relates the argument `i` by `Rᵢ` and the result by `R`.
  The proof `h` has the type `∀ a₁ x₁ … aₙ xₙ, R₁ a₁ x₁ → … → Rₙ aₙ xₙ → R e[a] e[x]`.

The proof of the rule applies `PureRefinement.bind` to `h₁ … hₙ₋₁` and `PureRefinement.map` to `hₙ`.

The command takes the declaration modifiers of `theorem`. The attribute `@[distill_pure]` registers
the rule, with its kind and priority: `@[local distill_pure high] distill_congr n t`. Without an
attribute, the command only declares the theorem, and `attribute [distill_pure] n` registers it
later.
-/

public meta section

open Lean Meta Elab Command Term

namespace Distillery.Tactic.Distill

syntax (name := distillCongrCmd) declModifiers "distill_congr" ident ppSpace term
  (" : " term " := " term)? : command

partial def arrowParts (t : Term) : Array Term :=
  match t with
  | `($a → $b) => #[a] ++ arrowParts b
  | _ => #[t]

def subscriptName (s : String) (i : Nat) : Name :=
  .mkSimple (s ++ String.ofList ((toString i).toList.map fun d => Char.ofNat (d.toNat + 0x2050)))

def withCongrFn (t : Term) (k : Array Expr → Expr → TermElabM α) : TermElabM α := do
  if t.raw.isIdent then
    let c ← instantiateMVars (← elabTerm (← `(@$t)) none)
    forallTelescope (← inferType c) fun ys _ => do
      let args ← ys.filterM fun y => return (← y.fvarId!.getBinderInfo).isExplicit
      let fixed := ys.filter (!args.contains ·)
      for y in fixed do
        if (← inferType y).hasAnyFVar fun f => args.any (·.fvarId! == f) then
          throwError "distill_congr: the argument {y} of {c} depends on an explicit argument"
      k fixed (← mkLambdaFVars args (mkAppN c ys))
  else
    let fn ← elabTerm t none
    synthesizeSyntheticMVars (postpone := .partial)
    k #[] (← instantiateMVars fn)

def mapBinderInfos (f : BinderInfo → BinderInfo) : Nat → Expr → Expr
  | k + 1, .forallE n d b bi => .forallE n d (mapBinderInfos f k b) (f bi)
  | _, e => e

def congrDecl (vars : Array Expr) (t : Term) (rel? : Option (Term × Term)) :
    TermElabM (Expr × Expr) :=
  withoutErrToSorry <| withCongrFn t fun fixed fn => do
  if fn.hasExprMVar then
    throwError "distill_congr: the function{indentExpr fn}\nhas holes. Ascribe its type."
  let (tys, B) ← lambdaTelescope fn fun as body => do
    unless body.getAppFn.isConst do
      throwError "distill_congr: the body{indentExpr body}\nof the function has no constant head"
    let tys ← as.mapM (inferType ·)
    let B ← inferType body
    for ty in tys.push B do
      if ty.hasAnyFVar fun f => as.any (·.fvarId! == f) then
        throwError "distill_congr: the type{indentExpr ty}\ndepends on an argument of the function"
    return (tys, B)
  let n := tys.size
  unless 1 ≤ n do
    throwError "distill_congr: the function has no arguments"
  let rels ← match rel? with
    | none => (tys.push B).mapM fun ty => return mkApp (mkConst ``Eq [← getLevel ty]) ty
    | some (rs, _) => do
      let parts := arrowParts rs
      unless parts.size == n + 1 do
        throwError "distill_congr: {parts.size} relations for a function of {n} arguments"
      let rels ← (tys.push B).zip parts |>.mapM fun (ty, r) => do
        elabTermEnsuringType r (← mkArrow ty (← mkArrow ty (mkSort .zero)))
      synthesizeSyntheticMVarsNoPostponing
      rels.mapM instantiateMVars
  let decl (s : String) (i : Nat) (bi : BinderInfo) (ty : Array Expr → TermElabM Expr) :=
    (subscriptName s (i + 1), bi, ty)
  let pairs := (Array.range n).flatMap fun i =>
    #[decl "a" i .implicit fun _ => pure tys[i]!, decl "x" i .implicit fun _ => pure tys[i]!]
  let props := (Array.range n).map fun i => decl "P" i .implicit fun _ => pure (mkSort .zero)
  let hyps := (Array.range n).map fun i => decl "h" i .default fun ys =>
    mkAppM ``Distillery.PureRefinement #[ys[2 * i]!, ys[2 * i + 1]!, ys[2 * n + i]!, rels[i]!]
  withLocalDecls (pairs ++ props ++ hyps) fun ys => do
    let as := (Array.range n).map fun i => ys[2 * i]!
    let xs := (Array.range n).map fun i => ys[2 * i + 1]!
    let Ps := ys[2 * n:3 * n].toArray
    let hs := ys[3 * n:].toArray
    let cv := (mkAppN fn as).headBeta
    let av := (mkAppN fn xs).headBeta
    let concl ← mkAppM ``Distillery.PureRefinement #[cv, av, mkAndN Ps.toList, rels[n]!]
    let h? ← rel?.mapM fun (_, hStx) => do
      let prems := (Array.range n).map fun i => (mkApp2 rels[i]! as[i]! xs[i]!).headBeta
      let hType := mapBinderInfos (fun _ => .default) (2 * n)
        (← mkForallFVars ys[:2 * n] (← mkArrowN prems (mkApp2 rels[n]! cv av).headBeta))
      let h ← elabTermEnsuringType hStx hType
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars h
    let rTypes := (Array.range n).map fun i => (subscriptName "r" (i + 1), fun _ : Array Expr =>
      pure (mkApp2 rels[i]! as[i]! xs[i]!))
    let proof ← withLocalDeclsD rTypes fun rs => do
      let inner ← match h? with
        | none => rs[1:].foldlM (init := ← mkCongrArg fn rs[0]!) fun p r => mkCongr p r
        | some h => pure (mkAppN h (ys[:2 * n].toArray ++ rs))
      (Array.range n).foldrM (init := inner) fun i acc => do
        let k ← mkLambdaFVars #[rs[i]!] acc
        let common := #[some tys[i]!, some tys[i]!, some B, some B, some as[i]!, some xs[i]!]
        if i + 1 == n then
          mkAppOptM ``Distillery.PureRefinement.map
            (common ++ #[some Ps[i]!, some rels[i]!, some cv, some av, some rels[n]!, some hs[i]!, some k])
        else
          mkAppOptM ``Distillery.PureRefinement.bind (common ++ #[some Ps[i]!,
            some (mkAndN Ps[i + 1:].toArray.toList), some rels[i]!, some cv, some av, some rels[n]!,
            some hs[i]!, some k])
    let type ← mkForallFVars ys concl
    let value ← mkLambdaFVars ys proof
    let used ← usedBinders (vars ++ fixed) #[type, value]
    let type ← levelMVarToParam (← instantiateMVars (← mkForallFVars used type))
    let value ← instantiateMVars (← mkLambdaFVars used value)
    if type.hasMVar || value.hasMVar then
      throwError "distill_congr: the rule has holes:{indentExpr type}"
    let implicit (bi : BinderInfo) := if bi.isInstImplicit then bi else .implicit
    return (mapBinderInfos implicit used.size type, value)

elab_rules : command
  | `(distillCongrCmd| $mods:declModifiers distill_congr $id:ident $t:term $[: $rels? := $h?]?) => do
    let modifiers ← elabModifiers mods
    let rel? := rels?.bind fun rs => h?.map (rs, ·)
    runTermElabM fun vars => do
      let { declName, docString?, .. } ←
        Term.expandDeclId (← getCurrNamespace) (← getLevelNames) id modifiers
      checkNotAlreadyDeclared declName
      addDeclarationRangesFromSyntax declName (← getRef) id
      withDeclName declName do
      applyAttributesAt declName modifiers.attrs .beforeElaboration
      let (type, value) ← congrDecl vars t rel?
      addDecl <| .thmDecl {
        name := declName, levelParams := ← levelParamsOf #[type, value], type, value }
      applyAttributesAt declName modifiers.attrs .afterTypeChecking
      addDocString' declName .missing docString?
      applyAttributesAt declName modifiers.attrs .afterCompilation
      withSaveInfoContext do
        addTermInfo' (isBinder := true) id (← mkConstWithLevelParams declName)

end Distillery.Tactic.Distill
