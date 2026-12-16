import Distillery.Tactic.VCGen.Frontend
import Distillery.Tactic.VCGen.SymSimpVariant

/-!
# The `distill_def` and `sym_simp_def` commands

`distill_def a xs : T from ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ distill [specs] with tac` defines `a : ∀ xs, T` as the
abstract program that `distill` synthesizes for `c`, and proves the refinement as the theorem
`a.refines`. In the statement, `a` is a variable of type `T` that stands for `a xs`. The command
replaces `a` by a synthesis hole, runs `distill` with the head definition of `c` unfolded and the
specs of the `distill` clause, and closes every VC with the `grind` step `tac`. In the synthesized
program, the command reduces the beta redexes and the projections of constructor applications.

`sym_simp_def a xs : T from c using v [ts]` defines `a : ∀ xs, T` as `c` simplified by the
`Sym.simp` variant `v` of `register_sym_simp`, and proves `a.eq : ∀ xs, c = a xs`. The theorems of
the declarations `ts` rewrite after the `post` simprocs of `v`. Without `v`, the default variant of
`Sym.simp` applies, as in `sym => simp [ts]`.

Both commands give `a` only the binders among `xs` that `T` or the body of `a` mentions, and the
binders that their types mention. The theorems `a.refines` and `a.eq` take all of `xs`.
-/

open Lean Meta Elab Command Term

namespace Distillery.Tactic.VCGen

open Lean.Elab.Tactic Lean.Elab.Tactic.VCGen

syntax (name := distillDefCmd)
  "distill_def " ident bracketedBinder* " : " term " from " term
    (&" distill " "[" term,* "]")? (ppSpace Lean.Parser.Tactic.invariantAlts)?
    (" with " vcgenDischarge)? : command

/-- The binders among `xs` that `es` mention, together with the binders that their types mention,
in the order of `xs`. -/
def usedBinders (xs : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut used : CollectFVars.State := {}
  for e in es do
    used := collectFVars used (← instantiateMVars e)
  for x in xs.reverse do
    if used.fvarSet.contains x.fvarId! then
      used := collectFVars used (← instantiateMVars (← inferType x))
  return xs.filter (used.fvarSet.contains ·.fvarId!)

/-- The universe parameters of `es`, in the order of their first occurrence. -/
def levelParamsOf (es : Array Expr) : MetaM (List Name) := do
  let mut st : CollectLevelParams.State := {}
  for e in es do
    st := collectLevelParams st (← instantiateMVars e)
  return st.params.toList

/-- The projection of the constructor application `s` to its field `i`. -/
def projectCtorApp? (s : Expr) (i : Nat) : MetaM (Option Expr) :=
  if s.isLit then return none else projectCore? s i

/-- `e` with every beta redex and every projection of a constructor application reduced. The
projections are the primitive projections `Expr.proj` and the applications of structure projection
functions. The result is definitionally equal to `e` by beta and projection reduction alone. -/
def reduceProjBeta (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let .proj _ i s := e then
      if let some v ← projectCtorApp? s i then return .visit v
    if let .const f _ := e.getAppFn then
      if let some info ← getProjectionFnInfo? f then
        let args := e.getAppArgs
        if h : info.numParams < args.size then
          if let some v ← projectCtorApp? args[info.numParams] info.i then
            return .visit (mkAppRange v (info.numParams + 1) args.size args)
    return .done e)

/-- `distill_def f xs : T from stmt distill [specs] with tac` synthesizes `f : ∀ xs, T` from the
refinement statement `stmt`, in which `f` stands for `f xs`, and proves `f.refines : ∀ xs, stmt`.
The run unfolds the head of the concrete program and takes the specs of the `distill` clause; the
`grind` step `tac` closes every verification condition. -/
elab_rules : command
  | `(distill_def $name $binders* : $type from $stmt $[distill [$specs,*]]? $[$invs?:invariantAlts]?
      $[with $tac?]?) =>
    liftTermElabM <| Term.elabBinders binders fun xs => do
    let (declName, _) ← mkDeclName (← getCurrNamespace) {} name.getId
    let T ← elabType type
    synthesizeSyntheticMVarsNoPostponing
    let stmtFn ← withLocalDeclD name.getId T fun x => do
      let e ← elabType stmt
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars #[x] (← instantiateMVars e)
    let hole ← mkFreshExprMVar T
    let goalType := stmtFn.beta #[hole]
    unless goalType.isAppOfArity ``Distillery.Refinement 23 do
      throwError "distill_def: the statement is not a refinement:{indentExpr goalType}"
    let proof ← mkFreshExprSyntheticOpaqueMVar goalType
    let specs := (specs.map (·.getElems)).getD #[]
    let distillStx ← match tac?, invs? with
      | some tac, some invs => `(tactic| distill [$specs,*] $invs:invariantAlts with $tac)
      | some tac, none => `(tactic| distill [$specs,*] with $tac)
      | none, some invs => `(tactic| distill [$specs,*] $invs:invariantAlts)
      | none, none => `(tactic| distill [$specs,*])
    let (vcs, _) ← Lean.Elab.runTactic proof.mvarId! distillStx
    unless vcs.isEmpty do
      let msg := vcs.foldl (fun acc vc => acc ++ m!"\n{vc}") m!""
      throwError "distill_def: unsolved verification conditions:{msg}\nprovide a `with` clause"
    let value ← reduceProjBeta (← instantiateMVars hole)
    if value.hasMVar then
      throwError "distill_def: the synthesized program has holes:{indentExpr value}"
    let ys ← usedBinders xs #[T, value]
    let defType ← instantiateMVars (← mkForallFVars ys T)
    let defValue ← instantiateMVars (← mkLambdaFVars ys value)
    let us ← levelParamsOf #[defType, defValue]
    addDecl <| .defnDecl {
      name := declName, levelParams := us, type := defType, value := defValue,
      hints := .regular 0, safety := .safe }
    enableRealizationsForConst declName
    addDeclarationRangesFromSyntax declName (← getRef) name
    let c := Lean.mkConst declName (us.map mkLevelParam)
    addTermInfo' (isBinder := true) name c
    let proof ← instantiateMVars proof
    if proof.hasMVar then
      throwError "distill_def: the refinement proof has holes"
    let thmType ← instantiateMVars (← mkForallFVars xs (stmtFn.beta #[mkAppN c ys]))
    let thmValue ← instantiateMVars (← mkLambdaFVars xs proof)
    addDecl <| .thmDecl {
      name := declName ++ `refines, levelParams := ← levelParamsOf #[thmType, thmValue],
      type := thmType, value := thmValue }
    addDeclarationRangesFromSyntax (declName ++ `refines) (← getRef) name

syntax (name := symSimpDefCmd)
  "sym_simp_def " ident bracketedBinder* " : " term " from " term
    (" using " (ident)? ("[" ident,* "]")?)? : command

/-- `sym_simp_def f xs : T from c using v [ts]` defines `f : ∀ xs, T` as `c` simplified by the
`Sym.simp` variant `v` with the extra theorems `ts`, and proves `f.eq : ∀ xs, c = f xs`. -/
elab_rules : command
  | `(sym_simp_def $name $binders* : $type from $c $[using $[$variant?]? $[[$extras?,*]]?]?) =>
    liftTermElabM <| Term.elabBinders binders fun xs => do
    let (declName, _) ← mkDeclName (← getCurrNamespace) {} name.getId
    let T ← elabType type
    let c ← Term.elabTermEnsuringType c T
    synthesizeSyntheticMVarsNoPostponing
    let c ← instantiateMVars c
    let variant := (variant?.bind id).map (·.getId) |>.getD .anonymous
    let extras ← ((extras?.bind id).map (·.getElems) |>.getD #[]).mapM
      fun id => realizeGlobalConstNoOverloadWithInfo id.raw
    let (value, proof) ← symSimpWithVariant c variant extras
    let value ← instantiateMVars value
    if value.hasMVar then throwError "sym_simp_def: the simplified program has holes:{indentExpr value}"
    let ys ← usedBinders xs #[T, value]
    let defType ← instantiateMVars (← mkForallFVars ys T)
    let defValue ← instantiateMVars (← mkLambdaFVars ys value)
    let us ← levelParamsOf #[defType, defValue]
    addDecl <| .defnDecl {
      name := declName, levelParams := us, type := defType, value := defValue,
      hints := .regular 0, safety := .safe }
    enableRealizationsForConst declName
    addDeclarationRangesFromSyntax declName (← getRef) name
    let f := Lean.mkConst declName (us.map mkLevelParam)
    addTermInfo' (isBinder := true) name f
    let proof ← instantiateMVars proof
    let thmType ← instantiateMVars (← mkForallFVars xs (← mkEq c (mkAppN f ys)))
    let thmValue ← instantiateMVars (← mkLambdaFVars xs proof)
    addDecl <| .thmDecl {
      name := declName ++ `eq, levelParams := ← levelParamsOf #[thmType, thmValue],
      type := thmType, value := thmValue }
    addDeclarationRangesFromSyntax (declName ++ `eq) (← getRef) name

end Distillery.Tactic.VCGen
