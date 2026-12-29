module

public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Simp
public import Lean.Elab.Tactic.VCGen.Util
public import Lean.Elab.Tactic.VCGen.Entails
public import Lean.Meta.Sym.Grind
public import Lean.Meta.Sym.InferType
public import Distillery.PureRefinement.Basic

/-!
# The `PureRefinement` solver

`@[distill_pure]` registers a rule whose conclusion is `PureRefinement cv av P Q`, keyed on `cv`.
The environment `PureEnv` of the solver holds the rules of the entries. An entry is a hypothesis
`hx : PureRefinement c x True Q` of the local context, or a conjunct of such a hypothesis. It
contributes two backward rules: `hx` itself, keyed on `c`, and `PureRefinement.rel hx : Q c x`,
keyed on its type. `RefSpec.pure_Demonic` introduces an entry at each bind, with a variable `c`. An
entry with a compound `c`, such as the register read `t.regs.get64 .rsi` of a state `t`, abstracts
that term. A hypothesis whose `c` is closed gives no entry. Of several entries for one term, the
solver applies the most recent one. The scope of a work item carries the environment of its local
context (`Scope.pureEnv` in `Shim.lean`), so a branch sees only the entries of that branch.

The solver closes a goal `PureRefinement cv ?av ?P Q` by recursion over `cv`, at the `simp`
normal form of each `cv`, and also under a `⊤ ⊑` precondition. It applies the first rule that
unifies with the goal, in this order: the environment rules for `cv`, and then the
`@[distill_pure]` rules by priority. It then solves the premises of that rule in order. A failed
premise is a failure of the goal. An `@[distill_pure]` rule without premises applies only if its
abstract value mentions no free variable of the `c` of an environment entry.

The solver solves the goal at a fresh precondition `?P₀` and simplifies `?P₀` to `P` with the
`simp` methods of the run. A goal whose guard is a hole gets `P`. A goal with a guard `P_goal`
gets `P` by the consequence rule `PureRefinement.weaken_pre`, with the verification condition
`P_goal → P`. A verification condition `Q c x` closes by the rule `PureRefinement.rel hx`.
-/

public section

open Lean Meta Sym Sym.Internal

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic Lean.Elab.Tactic.VCGen

/-- A `PureRefinement` rule: an `@[distill_pure]` theorem or the rule of an environment entry. -/
structure PureRule where
  /-- The pattern of the key: `cv` for a rule that concludes `PureRefinement cv av P Q`, and the
  whole conclusion for the rule `PureRefinement.rel hx`. -/
  key : Sym.Pattern
  rule : BackwardRule
  priority : Nat := 0
  /-- The index of the local declaration of an environment entry. -/
  index : Nat := 0

instance : Inhabited PureRule where
  default := { key := default, rule := { expr := default, pattern := default, resultPos := [] } }

instance : BEq PureRule where
  beq a b := a.rule.expr == b.rule.expr

/-- The `cv` argument of a conclusion `PureRefinement cv av P Q`. -/
def pureRefinementCV? (type : Expr) : Option Expr :=
  if type.isAppOfArity ``Distillery.PureRefinement 6 then type.getArg! 2 else none

def selectCV (type : Expr) : MetaM (Expr × Unit) := do
  let some cv := pureRefinementCV? type
    | throwError "@[distill_pure]: the conclusion{indentExpr type}\nis not `PureRefinement cv av P Q`"
  return (cv, ())

def mkPureRule (declName : Name) (priority : Nat) : MetaM PureRule := do
  let (key, _) ← Sym.mkPatternFromDeclWithKey declName selectCV
  return { key, rule := ← mkBackwardRuleFromDecl declName, priority }

initialize distillPureExt : SimpleScopedEnvExtension PureRule (DiscrTree PureRule) ←
  registerSimpleScopedEnvExtension {
    name := `distillPureMap
    initial := DiscrTree.empty
    addEntry := fun d r => Sym.insertPattern d r.key r }

initialize registerBuiltinAttribute {
  name := `distill_pure
  descr := "a `PureRefinement cv av P Q` rule for the value abstraction of the distill fork of vcgen"
  add := fun declName stx kind => do
    let prio ← getAttrParamOptPrio stx[1]
    distillPureExt.add (← MetaM.run' (mkPureRule declName prio)) kind
}

/-- The environment of the value solver: the rules of the entries of a local context. `outer` holds
the variables in scope of the abstract program. `keys` holds the concrete variable `c` of every
entry, and for an entry with a compound `c`, the variables of `c` outside `outer`. -/
structure PureEnv where
  outer : Std.HashSet FVarId := {}
  keys : Std.HashSet FVarId := {}
  /-- The rule `hx` of each entry `hx : PureRefinement c x True Q`, keyed on `c`. -/
  entries : DiscrTree PureRule := DiscrTree.empty
  /-- The rule `PureRefinement.rel hx`, keyed on `Q c x`. -/
  rels : DiscrTree PureRule := DiscrTree.empty
  deriving Inhabited

/-- The solutions of the value solver without a guard: for an abstract value `t`, the proof of
`PureRefinement c t True R` and its type. `fillAbstractHole` gives a hole applied to `t` the entry
of a variable `y := t` from it. -/
initialize pureSolutionsExt : SymExtension (Std.HashMap Expr (Expr × Expr)) ←
  registerSymExtension (pure {})

/-- The `simp` normal form `e'` of `e` with a proof of `e = e'`, or `e` with `none` if the run has
no `simp` methods or `simp` makes no progress. The solver builds terms over `e'` with the `SymM`
builders, so `e'` and the proof are shared. -/
def simpTerm (scope : Lean.Elab.Tactic.VCGen.Scope) (e : Expr) : VCGenM (Expr × Option Expr) := do
  match ← runSimp scope Sym.Simp.simp e with
  | .rfl .. => return (e, none)
  | .step e' proof .. => return (← shareCommon e', some (← shareCommon proof))

/-- The entries `PureRefinement c x True Q` that the proof `h : type` contains, with their proofs:
`h` itself, the entries of both sides of a conjunction, and the entries of the components of a
pair `PureRefinement (a, b) (x, y) True Eq`. -/
partial def pureEntries (type h : Expr) : SymM (Array (Expr × Expr)) := do
  let type ← instantiateMVarsS type
  if type.isAppOfArity ``Distillery.PureRefinement 6 && type.getArg! 4 matches .const ``True _ then
    let args := type.getAppArgs
    let c := args[2]!
    let x := args[3]!
    let isEq := args[5]!.isAppOfArity ``Eq 1
    unless isEq && c.isAppOfArity ``Prod.mk 4 && x.isAppOfArity ``Prod.mk 4 do
      return #[(type, h)]
    let us := c.getAppFn.constLevels!
    let [u, v] := us | return #[(type, h)]
    let (α, β, a, b) := (c.getArg! 0, c.getArg! 1, c.getArg! 2, c.getArg! 3)
    let (x₁, x₂) := (x.getArg! 2, x.getArg! 3)
    let tru ← mkConstS ``True
    let ea ← mkAppNS (← mkConstS ``Eq [.succ u]) #[α]
    let eb ← mkAppNS (← mkConstS ``Eq [.succ v]) #[β]
    let pa ← mkAppNS (← mkConstS ``Distillery.PureRefinement [u, u]) #[α, α, a, x₁, tru, ea]
    let pb ← mkAppNS (← mkConstS ``Distillery.PureRefinement [v, v]) #[β, β, b, x₂, tru, eb]
    let conj ← mkAppNS (← mkConstS ``And) #[pa, pb]
    let hc ← mkAppNS (← mkConstS ``Distillery.PureRefinement.prod_mk_and us) #[α, β, a, x₁, b, x₂, h]
    return #[(type, h)] ++ (← pureEntries conj hc)
  let_expr And a b := type | return #[]
  let ha ← mkAppNS (← mkConstS ``And.left []) #[a, b, h]
  let hb ← mkAppNS (← mkConstS ``And.right []) #[a, b, h]
  return (← pureEntries a ha) ++ (← pureEntries b hb)

/-- The entries `∀ R, PureRefinement c x True R` that the proof `h : type` contains, with `c`: `h`
itself, and the entries of the components of a pair. The result of dead code has such an entry
(`recordDeadPost`). -/
partial def anyRelEntries (type h : Expr) : SymM (Array (Expr × Expr)) := do
  let .forallE _ _ b _ := type | return #[]
  unless b.isAppOfArity ``Distillery.PureRefinement 6 && b.getArg! 5 == .bvar 0 do return #[]
  let (c, x) := (b.getArg! 2, b.getArg! 3)
  unless c.isAppOfArity ``Prod.mk 4 && x.isAppOfArity ``Prod.mk 4 do return #[(c, h)]
  let mut hs := #[(c, h)]
  for n in [``PureRefinement.fst_of_forall, ``PureRefinement.snd_of_forall] do
    let h ← shareCommon (← mkAppM n #[h])
    hs := hs ++ (← anyRelEntries (← shareCommon (← instantiateMVars (← Meta.inferType h))) h)
  return hs

/-- Add the entries of the local declaration `decl` to `env`. The entries are read from the type of
`decl` in the `simp` normal form of the run: a precondition that `solve` lifts into a hypothesis,
such as `RegsRel [(.rsp, rsp)] t` of the demo, states its entries only after `simp` unfolds it. -/
def PureEnv.insertLocal (env : PureEnv) (scope : Lean.Elab.Tactic.VCGen.Scope) (decl : LocalDecl) :
    VCGenM PureEnv := do
  let type ← instantiateMVarsS decl.type
  unless (← Sym.inferType type).isProp do return env
  let h ← mkFVarS decl.fvarId
  let (type', e?) ← simpTerm scope type
  let h ← match e? with
    | some e => mkAppNS (← mkConstS ``Eq.mp [0]) #[type, type', e, h]
    | none => pure h
  let mut env := env
  for (c, h) in ← anyRelEntries type' h do
    let (key, _) ← Sym.mkPatternFromExprWithKey h [] selectCV
    let rule ← (← mkBackwardRuleFromExpr h).shareCommon
    env := { env with
      keys := if c.isFVar then env.keys.insert c.fvarId! else env.keys
      entries := Sym.insertPattern env.entries key { key, rule, index := decl.index } }
  for (type, h) in ← pureEntries type' h do
    let c := type.getArg! 2
    -- The rules abstract a closed term, such as a state that a precondition fixes to a literal,
    -- and the variable of its entry can be out of the scope of a later hole.
    unless c.hasFVar do continue
    -- The pattern builders infer the type of `hx`, and the declared type can mention assigned
    -- metavariables, so `hx` is stated at its instantiated type.
    let hx ← mkAppNS (← mkConstS ``id [0]) #[type, h]
    let (key, _) ← Sym.mkPatternFromExprWithKey hx [] selectCV
    let entry : PureRule :=
      { key, rule := ← (← mkBackwardRuleFromExpr hx).shareCommon, index := decl.index }
    let args := type.getAppArgs
    let rel ← mkAppNS (← mkConstS ``Distillery.PureRefinement.rel type.getAppFn.constLevels!)
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!, hx]
    let relRule ← (← mkBackwardRuleFromExpr rel).shareCommon
    env := { env with
      keys := if c.isFVar then env.keys.insert c.fvarId! else
        (collectFVars {} c).fvarIds.foldl (fun ks x => if env.outer.contains x then ks else ks.insert x)
          env.keys
      entries := Sym.insertPattern env.entries entry.key entry
      rels := Sym.insertPattern env.rels relRule.pattern { key := relRule.pattern, rule := relRule } }
  return env

/-- Solve the goal `PureRefinement cv ?av ?P Q` from the environment and the rules. Returns `none`
on success, and otherwise the subterm of `cv` that no rule abstracts. -/
partial def solveCore (scope : Lean.Elab.Tactic.VCGen.Scope) (rules : DiscrTree PureRule)
    (env : PureEnv) (goal : MVarId) : VCGenM (Option Expr) := goal.withContext do
  let type ← instantiateMVarsS (← goal.getType)
  let some cv₀ := pureRefinementCV? type | return some type
  let (cv, e?) ← simpTerm scope cv₀
  let (goal, type) ← match e? with
    | none => pure (goal, type)
    | some e =>
      let args := type.getAppArgs
      let type' ← mkAppNS type.getAppFn (args.set! 2 cv)
      let g ← shareCommon (← mkFreshExprMVar type')
      let ofCvEq ← mkConstS ``PureRefinement.of_conc_eq type.getAppFn.constLevels!
      goal.assign (← mkAppNS ofCvEq #[args[0]!, args[1]!, cv₀, args[3]!, args[4]!, args[5]!, cv, g, e])
      pure (g.mvarId!, type')
  let mctx ← getMCtx
  -- The most recent entry of a concrete term comes first: a later read of the state rebinds it.
  let entries := (Sym.getMatch mctx env.entries cv).insertionSort (·.index > ·.index)
  if entries.isEmpty then
    if let some val ← cv.fvarId?.bindM (·.getValue?) then
      let val ← shareCommon val
      trace[Elab.Tactic.Do.vcgen] "pure goal {type}: the value of the local definition {cv}"
      let g ← shareCommon (← mkFreshExprMVar (← mkAppNS type.getAppFn (type.getAppArgs.set! 2 val)))
      goal.assign g
      return ← solveCore scope rules env g.mvarId!
  let candidates := entries ++ (Sym.getMatch mctx rules cv).insertionSort (·.priority > ·.priority)
  trace[Elab.Tactic.Do.vcgen] "pure goal {type}: {entries.size} entries, {candidates.size} candidates"
  for h : i in [0:candidates.size] do
    let r := candidates[i]
    let .goals premises ← r.rule.apply goal
      | trace[Elab.Tactic.Do.vcgen] "pure rule {r.rule.expr} does not apply"
        continue
    if entries.size ≤ i && premises.isEmpty &&
        (← instantiateMVarsS (type.getArg! 3)).hasAnyFVar env.keys.contains then
      trace[Elab.Tactic.Do.vcgen] "pure rule {r.rule.expr} abstracts to a variable of an entry"
      return some cv
    trace[Elab.Tactic.Do.vcgen] "pure rule {r.rule.expr} applies with {premises.length} premises"
    for p in premises do
      -- The rule returns the argument metavariables of its premises: a proof premise is a goal, and
      -- an argument that a solved premise assigns is skipped.
      if (← p.isAssigned) || !(← Meta.isProp (← p.getType)) then continue
      if let some t ← solveCore scope rules env p then return some t
    return none
  return some cv

/-- `true` iff `goal` is a `PureRefinement` goal, or a `PureRefinement` goal under `⊤ ⊑`. -/
def isPureRefinementGoal (goal : MVarId) : SymM Bool := do
  let type ← instantiateMVarsIfMVarAppS (← goal.getType)
  if let some (.sort .zero, _, pre, rhs) := type.app4? ``Lean.Order.PartialOrder.rel then
    return (← instantiateMVarsIfMVarAppS pre).isAppOf ``Lean.Order.top
      && (← instantiateMVarsIfMVarAppS rhs).isAppOfArity ``Distillery.PureRefinement 6
  return type.isAppOfArity ``Distillery.PureRefinement 6

/-- Close the goal `PureRefinement cv ?av P_goal Q`. The precondition and the abstract value are
simplified with the `simp` methods of the run. The solution's precondition `P` meets `P_goal` by
the consequence rule `PureRefinement.weaken_pre`: when `P_goal` is not `P`, the premise
`hpre : P_goal → P` is a new goal. If the abstract value `av'` of the goal is an unassigned
metavariable, the solver assigns `av` to it. Otherwise the solution meets `av'` by
`PureRefinement.of_abs_eq`, with the new goal `av = av'`.
Throws if no rule abstracts a subterm of `cv`. -/
def solvePureRefinement (scope : Lean.Elab.Tactic.VCGen.Scope) (env : PureEnv) (goal : MVarId) :
    VCGenM (List MVarId) := do
  let goal ← elimTopPre goal
  goal.withContext do
    let type ← instantiateMVarsS (← goal.getType)
    let head := type.getAppFn
    let args := type.getAppArgs
    let av₀ ← shareCommon (← mkFreshExprMVar args[1]!)
    let P₀ ← shareCommon (← mkFreshExprMVar (mkSort .zero))
    let aux ← shareCommon (← mkFreshExprMVar (← mkAppNS head ((args.set! 3 av₀).set! 4 P₀)))
    if let some t ← solveCore scope (distillPureExt.getState (← getEnv)) env aux.mvarId! then
      throwError "distill: no `@[distill_pure]` rule abstracts{indentExpr t}"
    let av₀ ← instantiateMVarsS av₀
    let P₀ ← instantiateMVarsS P₀
    let (av, eav?) ← simpTerm scope av₀
    let (P, eP?) ← simpTerm scope P₀
    let us := head.constLevels!
    let mut prf := aux
    if let some eP := eP? then
      prf ← mkAppNS (← mkConstS ``Distillery.PureRefinement.of_pre_eq us)
        #[args[0]!, args[1]!, args[2]!, av₀, P₀, P, args[5]!, prf, eP]
    if let some eav := eav? then
      prf ← mkAppNS (← mkConstS ``PureRefinement.of_abs_eq us)
        #[args[0]!, args[1]!, args[2]!, av₀, P, args[5]!, av, prf, eav]
    if P.isConstOf ``True && av.hasFVar && !av.isFVar then
      let ty ← mkAppNS head (((args.set! 3 av).set! 4 P))
      pureSolutionsExt.modifyState (·.insert av (ty, prf))
    let av' ← instantiateMVarsS args[3]!
    let mut newGoals := []
    unless av'.isMVar && (← isDefEqS av' av) do
      let eqType ← mkAppNS (← mkConstS ``Eq [.succ us[1]!]) #[args[1]!, av, av']
      let hval ← shareCommon (← mkFreshExprSyntheticOpaqueMVar eqType (tag := `hval))
      prf ← mkAppNS (← mkConstS ``PureRefinement.of_abs_eq us)
        #[args[0]!, args[1]!, args[2]!, av, P, args[5]!, av', prf, hval]
      newGoals := [hval.mvarId!]
    if ← isDefEqS args[4]! P then
      goal.assign prf
      return newGoals
    let Pgoal ← instantiateMVarsS args[4]!
    let hpreType ← mkForallS `h .default Pgoal P
    let hpre ← shareCommon (← mkFreshExprSyntheticOpaqueMVar hpreType (tag := `hpre))
    goal.assign (← mkAppNS (← mkConstS ``Distillery.PureRefinement.weaken_pre us)
      #[args[0]!, args[1]!, args[2]!, av', P, Pgoal, args[5]!, prf, hpre])
    return hpre.mvarId! :: newGoals

/-- Close a verification condition `Q c x` with the rule `PureRefinement.rel hx` of an entry `hx` of
`env`. -/
def closeByEntry (env : PureEnv) (goal : MVarId) : VCGenM Bool := goal.withContext do
  let type ← instantiateMVarsS (← goal.getType)
  for r in Sym.getMatch (← getMCtx) env.rels type do
    if let .goals gs ← r.rule.apply goal then
      if ← gs.allM (·.isAssigned) then return true
  return false

end Distillery.Tactic.Distill
