module

public import Distillery.Tactic.Distill.Frontend
public meta import Distillery.Tactic.Distill.Frontend
public import Distillery.Tactic.Distill.SymSimpVariant
public meta import Distillery.Tactic.Distill.SymSimpVariant
public import Distillery.RefSpec.Basic
public meta import Distillery.RefSpec.Basic
public import Distillery.RefSpec.Loop
public meta import Distillery.RefSpec.Loop
public import Distillery.Delab
public meta import Distillery.Delab

/-!
# The `synth_def` command

`synth_def a xs : T from stmt by tac` defines `a : ∀ xs, T` by a tactic proof of the proposition
`stmt`, in which `a` is a variable of type `T` that stands for `a xs`. The command replaces `a` by a
hole `?a : T`, and runs `tac` on the goal `stmt[a := ?a]`. The tactic block closes the goal and
assigns `?a`. The command reduces the beta redexes and the projections of constructor applications,
and eta-expands the alternatives of matchers, in the value of `?a`, defines `a` as the result, and states the proof as the theorem
`a.synth_spec : ∀ xs, stmt[a := a xs]`. The definition `a` takes only the binders among `xs` that `T` or
the value mentions, and the binders that their types mention. The theorem `a.synth_spec` takes all of
`xs`.

Two tactics assign the hole:

* `distill [specs] with g` synthesizes the abstract program `a` of a refinement
  `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`.
* `sym_simp_synth v [ts]` closes an equation `c = a` and assigns to `a` the `Sym.simp` normal form
  of `c` (`Distillery.Tactic.Distill.SymSimpVariant`).

For example, `synth_def b (x : Nat) : Nat from (x + 0) * 1 = b by sym_simp_synth [Nat.mul_one]`
defines `b := fun x => x` and proves `b.synth_spec : ∀ x, (x + 0) * 1 = b x`.

Two macros expand to `synth_def`:

* `distill_def a xs : T from stmt using [specs] invariants … with g` is
  `synth_def a xs : T from stmt by distill [specs] invariants … with g`, followed by
  `distill_synth_spec% a`, which adds the attribute `distill` to `a.synth_spec` if `synth_def`
  declared it. The list `[specs]` is the list of `distill`. The clauses `using`, `invariants` and
  `with` are optional.
* `sym_simp_def a xs : T from c using v [ts]` is
  `synth_def a xs : T from c = a by sym_simp_synth v [ts]`. The clause `using`, the variant `v` and
  the list `[ts]` are optional.
-/

public meta section

open Lean Meta Elab Command Term

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen

syntax (name := synthDefCmd)
  "synth_def " ident bracketedBinder* " : " term " from " term " by " Lean.Parser.Tactic.tacticSeq :
    command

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

/-- The matcher application `e` with a `fun` for each variable of each alternative: the alternative
`pure` of a constructor with one argument becomes `fun x => pure x`. -/
def etaExpandAlts (e : Expr) : MetaM Expr := do
  let some app ← matchMatcherApp? e | return e
  if (app.altNumParams.zip app.alts).all fun (n, alt) => n ≤ alt.getNumHeadLambdas then return e
  let alts ← (app.altNumParams.zip app.alts).mapM fun (n, alt) => do
    if n ≤ alt.getNumHeadLambdas then return alt
    forallBoundedTelescope (← inferType alt) n fun xs _ => mkLambdaFVars xs (alt.beta xs)
  return { app with alts }.toExpr

/-- `e` with every beta redex and every projection of a constructor application reduced, and with the
alternatives of its matchers eta-expanded (`etaExpandAlts`). The projections are the primitive
projections `Expr.proj` and the applications of structure projection functions. The result is
definitionally equal to `e` by beta, eta and projection reduction alone. -/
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
    return .done (← etaExpandAlts e))

elab_rules : command
  | `(synth_def $name $binders* : $type from $stmt by $tac) =>
    liftTermElabM <| Term.elabBinders binders fun xs => do
    let (declName, _) ← mkDeclName (← getCurrNamespace) {} name.getId
    let T ← elabType type
    synthesizeSyntheticMVarsNoPostponing
    let stmtFn ← withLocalDeclD name.getId T fun x => do
      let e ← elabType stmt
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars #[x] (← instantiateMVars e)
    let hole ← mkFreshExprMVar T
    let proof ← mkFreshExprSyntheticOpaqueMVar (stmtFn.beta #[hole])
    let goals ← Term.withSynthesize <|
      Tactic.run proof.mvarId! (Tactic.evalTactic tac *> Tactic.pruneSolvedGoals)
    unless goals.isEmpty do
      throwError "synth_def: unsolved goals:{goals.foldl (fun acc g => acc ++ m!"\n{g}") m!""}"
    let value ← instantiateMVars hole
    if value.isMVar then
      throwError "synth_def: the tactic block does not assign `{name.getId}`"
    if value.hasMVar then
      throwError "synth_def: the value of `{name.getId}` has holes:{indentExpr value}"
    let value ← reduceProjBeta (← value.resolveBinderNameHint)
    let proof ← instantiateMVars proof
    if proof.hasMVar then
      throwError "synth_def: the proof has holes"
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
    let thmType ← instantiateMVars (← mkForallFVars xs (stmtFn.beta #[mkAppN c ys]))
    let thmValue ← instantiateMVars (← mkLambdaFVars xs proof)
    addDecl <| .thmDecl {
      name := declName ++ `synth_spec, levelParams := ← levelParamsOf #[thmType, thmValue],
      type := thmType, value := thmValue }
    addDeclarationRangesFromSyntax (declName ++ `synth_spec) (← getRef) name

syntax (name := distillDefCmd)
  "distill_def " ident bracketedBinder* " : " term " from " term
    (" using " "[" withoutPosition((Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
      Lean.Parser.Tactic.simpLemma),*,?) "]")?
    (ppSpace Lean.Parser.Tactic.invariantAlts)? (" with " vcgenDischarge)? : command

syntax (name := distillSynthSpecCmd) "distill_synth_spec% " ident : command

elab_rules : command
  | `(distill_synth_spec% $name) => do
    let n := name.getId
    let ns ← getCurrNamespace
    let declName := if rootNamespace.isPrefixOf n then n.replacePrefix rootNamespace .anonymous
      else ns ++ n
    let specName := declName ++ `synth_spec
    unless (← getEnv).contains specName do return
    let spec := mkIdentFrom name (rootNamespace ++ specName) (canonical := false)
    elabCommand (← `(attribute [distill] $spec))

macro_rules
  | `(distill_def $name $binders* : $type from $stmt $[using [$specs?,*]]?
      $[$invs?:invariantAlts]? $[with $g?]?) => do
    let specs := specs?.getD ⟨#[]⟩
    let tac ← match invs?, g? with
      | some invs, some g => `(tactic| distill [$specs,*] $invs:invariantAlts with $g)
      | some invs, none => `(tactic| distill [$specs,*] $invs:invariantAlts)
      | none, some g => `(tactic| distill [$specs,*] with $g)
      | none, none => `(tactic| distill [$specs,*])
    let tacs ← `(Lean.Parser.Tactic.tacticSeq| $tac:tactic)
    let synth ← `(synth_def $name $binders* : $type from $stmt by $tacs)
    let attr ← `(distill_synth_spec% $name)
    return mkNullNode #[synth, attr]

syntax (name := symSimpDefCmd)
  "sym_simp_def " ident bracketedBinder* " : " term " from " term
    (" using " (ppSpace colGt ident)? (" [" ident,* "]")?)? : command

macro_rules
  | `(sym_simp_def $name $binders* : $type from $c $[using $[$v?]? $[[$ts?,*]]?]?) => do
    let v? := v?.join
    let ts? := ts?.join
    let tac ← match v?, ts? with
      | some v, some ts => `(tactic| sym_simp_synth $v [$ts,*])
      | some v, none => `(tactic| sym_simp_synth $v)
      | none, some ts => `(tactic| sym_simp_synth [$ts,*])
      | none, none => `(tactic| sym_simp_synth)
    let tacs ← `(Lean.Parser.Tactic.tacticSeq| $tac:tactic)
    let a := mkIdentFrom name name.getId (canonical := false)
    `(synth_def $name $binders* : $type from $c = $a by $tacs)

end Distillery.Tactic.Distill
