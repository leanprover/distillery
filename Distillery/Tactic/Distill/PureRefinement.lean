module

public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Simp
public import Lean.Elab.Tactic.VCGen.Util
public import Lean.Elab.Tactic.VCGen.Entails
public import Lean.Meta.Sym.Grind
public import Lean.Meta.Sym.InferType
public import Lean.Meta.Sym.InstantiateS
public import Distillery.PureRefinement.Basic
public import Distillery.Tactic.Distill.HolePattern

/-!
# The `PureRefinement` solver

`@[distill_pure]` registers a rule whose conclusion is `PureRefinement cv av P Q`, keyed on `cv`.
The environment `PureEnv` of the solver holds the rules of the entries. An entry is a hypothesis
`hx : PureRefinement c x True Q` of the local context, or a conjunct of such a hypothesis. It
contributes two backward rules: `hx` itself, keyed on `c`, and `PureRefinement.rel hx : Q c x`,
keyed on its type. `RefSpec.pure_Demonic` introduces an entry at each bind, with a variable `c`. An
entry with a compound `c`, such as the register read `t.regs.get64 .rsi` of a state `t`, abstracts
that term. A hypothesis whose `c` is closed gives no entry. A program that reads its state twice has
two entries for one term. Of these entries, the solver applies the most recent one whose `x` is in scope
at the abstract value of the goal (`ValueScope`). The scope of a work item carries the environment of its local
context (`Scope.pureEnv` in `Shim.lean`), so a branch sees only the entries of that branch.

The solver closes a goal `PureRefinement cv ?av ?P Q` by recursion over `cv`, at the `simp`
normal form of each `cv`, and also under a `⊤ ⊑` precondition. It applies the first rule that
unifies with the goal, in this order: the environment rules for `cv`, and then the
`@[distill_pure]` rules by priority. It then solves the premises of that rule in order. A failed
premise is a failure of the goal. An `@[distill_pure]` rule without premises applies only if its
abstract value mentions no free variable of the `c` of an environment entry, also not through a
local definition.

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
  /-- The abstract value of an environment entry. -/
  value : Expr := default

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
  /-- The types and the proofs of the entries of each pair `c`, the most recent one first, keyed on `c`.
  The entry of a component such as `c.2.1` follows from one of them (`pairEntry?`). -/
  pairs : Std.HashMap ExprPtr (List (Expr × Expr)) := {}
  deriving Inhabited

/-- The variables that an abstract value can mention: `vars`, and the variables of `lctxs`. -/
structure ValueScope where
  lctxs : Array LocalContext
  vars : Std.HashSet FVarId

/-- The scope of the abstract value `e`: the variables of `e` and of the local contexts of its holes.
For the hole `?f i`, it is `i` and the local context of `?f`. For the value `i + 1`, it is `i`. -/
def valueScope (e : Expr) : MetaM ValueScope := do
  let lctxs ← (e.collectMVars {}).result.mapM fun h => return (← h.getDecl).lctx
  return { lctxs, vars := .ofArray (collectFVars {} e).fvarIds }

/-- `true` iff the variables of `e` are in scope. -/
def ValueScope.covers (vs : ValueScope) (e : Expr) : Bool :=
  !e.hasAnyFVar fun x => !(vs.vars.contains x || vs.lctxs.any (·.contains x))

/-- The `PureRefinement` goal `PureRefinement c c' True R` at the universes of `T` and `τ`. -/
def mkEntryType (T τ c c' R : Expr) : VCGenM Expr := do
  let u := (← Sym.getLevel T).dec.getD .zero
  let v := (← Sym.getLevel τ).dec.getD .zero
  mkAppNS (← mkConstS ``Distillery.PureRefinement [u, v]) #[T, τ, c, c', ← mkConstS ``True, R]

/-- The solutions of the value solver without a guard: for an abstract value `t`, the proof of
`PureRefinement c t True R` and its type. `wpHole?` gives a hole applied to `t` the entry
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

/-- The components of the pair `c : α × β`: the arguments of a `Prod.mk`, and otherwise the
projections `c.1` and `c.2`. -/
def pairComponents (us : List Level) (α β c : Expr) : SymM (Expr × Expr) := do
  if c.isAppOfArity ``Prod.mk 4 then return (c.getArg! 2, c.getArg! 3)
  return (← mkAppNS (← mkConstS ``Prod.fst us) #[α, β, c],
    ← mkAppNS (← mkConstS ``Prod.snd us) #[α, β, c])

/-- The entries of the two components of a pair, each with its proof, from the entry `h : type` of the
pair, or `none` if `type` relates no pairs by `Eq` or `ProdRel`. From
`h : PureRefinement c x True Eq` for `c : Nat × Nat`, the entries are `PureRefinement c.1 x.1 True Eq`
and `PureRefinement c.2 x.2 True Eq`. From an entry under `ProdRel R S`, the relations are `R` and
`S`. -/
def componentEntries? (type h : Expr) : SymM (Option ((Expr × Expr) × (Expr × Expr))) := do
  unless type.isAppOfArity ``Distillery.PureRefinement 6 do return none
  let #[T, T', c, x, tru, rel] := type.getAppArgs | return none
  let_expr f@Prod α β := T | return none
  let_expr f'@Prod α' β' := T' | return none
  let us := f.constLevels!
  let us' := f'.constLevels!
  let ([u, v], [u', v']) := (us, us') | return none
  let (R, S, hc) ←
    if rel.isAppOfArity ``Eq 1 then
      pure (← mkAppNS (← mkConstS ``Eq [.succ u]) #[α], ← mkAppNS (← mkConstS ``Eq [.succ v]) #[β],
        ← mkAppNS (← mkConstS ``Distillery.PureRefinement.prod_eq us) #[α, β, c, x, h])
    else if rel.isAppOfArity ``Distillery.ProdRel 6 then
      let (R, S) := (rel.getArg! 4, rel.getArg! 5)
      pure (R, S, ← mkAppNS (← mkConstS ``Distillery.PureRefinement.prod_rel (us ++ us'))
        #[α, β, α', β', R, S, c, x, h])
    else return none
  let (c₁, c₂) ← pairComponents us α β c
  let (x₁, x₂) ← pairComponents us' α' β' x
  let p₁ ← mkAppNS (← mkConstS ``Distillery.PureRefinement [u, u']) #[α, α', c₁, x₁, tru, R]
  let p₂ ← mkAppNS (← mkConstS ``Distillery.PureRefinement [v, v']) #[β, β', c₂, x₂, tru, S]
  return some ((p₁, ← mkAppNS (← mkConstS ``And.left []) #[p₁, p₂, hc]),
    (p₂, ← mkAppNS (← mkConstS ``And.right []) #[p₁, p₂, hc]))

/-- The entries `PureRefinement c x True Q` that the proof `h : type` contains, with their proofs:
`h` itself, the entries of both sides of a conjunction, and the entries of `a` and `b` for an entry
of a pair `(a, b)`. -/
partial def pureEntries (type h : Expr) : SymM (Array (Expr × Expr)) := do
  let type ← instantiateMVarsS type
  if type.isAppOfArity ``Distillery.PureRefinement 6 && type.getArg! 4 matches .const ``True _ then
    unless (type.getArg! 2).isAppOfArity ``Prod.mk 4 do return #[(type, h)]
    let some ((p₁, h₁), (p₂, h₂)) ← componentEntries? type h | return #[(type, h)]
    return #[(type, h)] ++ (← pureEntries p₁ h₁) ++ (← pureEntries p₂ h₂)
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
  for n in [``Prod.fst, ``Prod.snd] do
    let proj (p : Expr) : SymM Expr := do
      mkAppNS (← mkConstS n p.getAppFn.constLevels!) (p.getAppArgs.extract 0 2)
    let h ← shareCommon (← mkAppM ``PureRefinement.of_forall #[h, ← proj c, ← proj x])
    hs := hs ++ (← anyRelEntries (← shareCommon (← instantiateMVars (← Meta.inferType h))) h)
  return hs

/-- The type and the proof of the most recent entry of `c` in the scope `vs`, for a pair `c` with an entry, a component of such a
pair, or a local definition of one. For the entry `PureRefinement c x True Eq` and the term `c.2.1`, the type is
`PureRefinement c.2.1 x.2.1 True Eq`. -/
partial def PureEnv.pairEntry? (env : PureEnv) (vs : ValueScope) (c : Expr) :
    SymM (Option (Expr × Expr)) := do
  if let some es := env.pairs[ExprPtr.mk c]? then
    return es.find? (fun (type, _) => vs.covers (type.getArg! 3)) <|> es.head?
  if let .fvar x := c then
    let some val ← x.getValue? | return none
    let some (type, h) ← env.pairEntry? vs (← shareCommon val) | return none
    return some (← mkAppNS type.getAppFn (type.getAppArgs.set! 2 c), h)
  let fst := c.isAppOfArity ``Prod.fst 3
  unless fst || c.isAppOfArity ``Prod.snd 3 do return none
  let some (type, h) ← env.pairEntry? vs c.appArg! | return none
  let some (e₁, e₂) ← componentEntries? type h | return none
  return some (if fst then e₁ else e₂)

/-- The proof `h : type` of an entry, stated at `type`. The pattern builders infer the type of the
proof, and the declared type of a hypothesis can mention assigned metavariables. -/
def mkEntryProof (type h : Expr) : SymM Expr := do
  mkAppNS (← mkConstS ``id [0]) #[type, h]

/-- The solver rule of the entry `hx : PureRefinement c x True Q`. -/
def mkEntryRule (hx x : Expr) (index : Nat) : SymM PureRule := do
  let (key, _) ← Sym.mkPatternFromExprWithKey hx [] selectCV
  return { key, rule := ← (← mkBackwardRuleFromExpr hx).shareCommon, index, value := x }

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
    let hx ← mkEntryProof type h
    let entry ← mkEntryRule hx (type.getArg! 3) decl.index
    let args := type.getAppArgs
    let rel ← mkAppNS (← mkConstS ``Distillery.PureRefinement.rel type.getAppFn.constLevels!)
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!, hx]
    let relRule ← (← mkBackwardRuleFromExpr rel).shareCommon
    env := { env with
      keys := if c.isFVar then env.keys.insert c.fvarId! else
        (collectFVars {} c).fvarIds.foldl (fun ks x => if env.outer.contains x then ks else ks.insert x)
          env.keys
      entries := Sym.insertPattern env.entries entry.key entry
      rels := Sym.insertPattern env.rels relRule.pattern { key := relRule.pattern, rule := relRule }
      pairs := if (type.getArg! 0).isAppOfArity ``Prod 2 then
          env.pairs.alter (ExprPtr.mk c) fun es? => some ((type, h) :: es?.getD [])
        else env.pairs }
  return env

/-- `true` iff `e` mentions a variable of `env.keys`, also through the value of a local definition,
such as `some i` with `i := c.1` for the entry of `c`. -/
def PureEnv.mentionsKey (env : PureEnv) (e : Expr) : MetaM Bool := do
  let mut s := collectFVars {} e
  let mut i := 0
  repeat
    let some x := s.fvarIds[i]? | break
    if env.keys.contains x then return true
    if let some val ← x.getValue? then s := collectFVars s val
    i := i + 1
  return false

/-- Solve the goal `PureRefinement cv ?av ?P Q` from the environment and the rules. Returns `none`
on success, and otherwise the subterm of `cv` that no rule abstracts. The entries whose abstract value is
in the scope `vs` come first. No rule abstracts a value `?f c` with
an open function `?f`: the rule that introduced `?f` does not determine it. -/
partial def solveCore (scope : Lean.Elab.Tactic.VCGen.Scope) (rules : DiscrTree PureRule)
    (env : PureEnv) (vs : ValueScope) (goal : MVarId) : VCGenM (Option Expr) := goal.withContext do
  let type ← instantiateMVarsS (← goal.getType)
  let some cv₀ := pureRefinementCV? type | return some type
  if cv₀.getAppFn.isMVar then return some cv₀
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
  let mut entries := (Sym.getMatch mctx env.entries cv).insertionSort (·.index > ·.index)
  let (inScope, rest) := entries.partition (vs.covers ·.value)
  entries := inScope ++ rest
  if inScope.isEmpty then
    if let some (type, h) ← env.pairEntry? vs cv then
      let r ← mkEntryRule (← mkEntryProof type h) (type.getArg! 3) 0
      entries := if vs.covers r.value then #[r] ++ rest else rest.push r
  if entries.isEmpty then
    if let some val ← cv.fvarId?.bindM (·.getValue?) then
      let val ← shareCommon val
      trace[Elab.Tactic.Do.vcgen] "pure goal {type}: the value of the local definition {cv}"
      let g ← shareCommon (← mkFreshExprMVar (← mkAppNS type.getAppFn (type.getAppArgs.set! 2 val)))
      goal.assign g
      return ← solveCore scope rules env vs g.mvarId!
  let candidates := entries ++ (Sym.getMatch mctx rules cv).insertionSort (·.priority > ·.priority)
  trace[Elab.Tactic.Do.vcgen] "pure goal {type}: {entries.size} entries, {candidates.size} candidates"
  for h : i in [0:candidates.size] do
    let r := candidates[i]
    let .goals premises ← r.rule.apply goal
      | trace[Elab.Tactic.Do.vcgen] "pure rule {r.rule.expr} does not apply"
        continue
    if entries.size ≤ i && premises.isEmpty &&
        (← env.mentionsKey (← instantiateMVarsS (type.getArg! 3))) then
      let t ← instantiateMVarsS (type.getArg! 3)
      if isSameExpr t cv then return some cv
      trace[Elab.Tactic.Do.vcgen] "pure rule {r.rule.expr} abstracts to the concrete value {t}"
      setMCtx mctx
      return ← solveVia r t goal type
    trace[Elab.Tactic.Do.vcgen] "pure rule {r.rule.expr} applies with {premises.length} premises"
    for p in premises do
      -- The rule returns the argument metavariables of its premises: a proof premise is a goal, and
      -- an argument that a solved premise assigns is skipped.
      if (← p.isAssigned) || !(← Meta.isProp (← p.getType)) then continue
      if let some t ← solveCore scope rules env vs p then return some (if t.getAppFn.isMVar then cv else t)
    return none
  return some cv
where
  /-- Solve `PureRefinement c ?x ?P R` by a rule `r` that proves `PureRefinement c t P₁ R`, where `t` mentions
  an entry: the goal continues at `PureRefinement t ?x ?P₂ Eq`. For `t := c.toNat` and the entry
  `PureRefinement c.toNat n True Eq`, the value is `n`. -/
  solveVia (r : PureRule) (t : Expr) (goal : MVarId) (type : Expr) : VCGenM (Option Expr) := do
    let args := type.getAppArgs
    let head := type.getAppFn
    let P₁ ← shareCommon (← mkFreshExprMVar (mkSort .zero))
    let P₂ ← shareCommon (← mkFreshExprMVar (mkSort .zero))
    let h₁ ← shareCommon (← mkFreshExprMVar (← mkAppNS head ((args.set! 3 t).set! 4 P₁)))
    let .goals _ ← r.rule.apply h₁.mvarId! | return some args[2]!
    let some v := head.constLevels![1]? | return some args[2]!
    let eq ← mkAppNS (← mkConstS ``Eq [.succ v]) #[args[1]!]
    let h₂ ← shareCommon (← mkFreshExprMVar
      (← mkAppNS (← mkConstS ``Distillery.PureRefinement [v, v]) #[args[1]!, args[1]!, t, args[3]!, P₂, eq]))
    let R ← instantiateMVarsS args[5]!
    let prf ← mkAppNS (← mkConstS ``PureRefinement.trans_eq head.constLevels!)
      #[args[0]!, args[1]!, args[2]!, args[3]!, P₁, P₂, R, t, h₁, h₂]
    unless ← isDefEqS args[4]! (← mkAppNS (← mkConstS ``And) #[P₁, P₂]) do return some args[2]!
    goal.assign prf
    return (← solveCore scope rules env vs h₂.mvarId!).map fun _ => args[2]!

/-- `true` iff `goal` is a `PureRefinement` goal, or a `PureRefinement` goal under `⊤ ⊑`. -/
def isPureRefinementGoal (goal : MVarId) : SymM Bool := do
  let type ← instantiateMVarsIfMVarAppS (← goal.getType)
  if let some (.sort .zero, _, pre, rhs) := type.app4? ``Lean.Order.PartialOrder.rel then
    return (← instantiateMVarsIfMVarAppS pre).isAppOfArity ``Lean.Order.top 2
      && (← instantiateMVarsIfMVarAppS rhs).isAppOfArity ``Distillery.PureRefinement 6
  return type.isAppOfArity ``Distillery.PureRefinement 6

/-- Whether `h` is an open hole of a pair type. -/
def isPairHole (h : MVarId) : MetaM Bool := do
  return (← h.getKind) matches .natural && !(← h.isAssigned) && !(← h.isDelayedAssigned) &&
    (← instantiateMVars (← h.getType)).isAppOfArity ``Prod 2

/-- Assign `(?x, ?y)` to the pair hole `h`, and return `(?x, ?y)`. -/
def openPairHole (h : MVarId) : SymM Expr := h.withContext do
  let_expr f@Prod α β := ← instantiateMVarsS (← h.getType) | return mkMVar h
  let x ← shareCommon (← mkFreshExprMVar α)
  let y ← shareCommon (← mkFreshExprMVar β)
  let p ← mkAppNS (← mkConstS ``Prod.mk f.constLevels!) #[α, β, x, y]
  h.assign p
  return p

/-- The component index and the pair of a projection `p.1` or `p.2`. -/
def pairProj? (e : Expr) : Option (Nat × Expr) :=
  match_expr e with
  | Prod.fst _ _ p => some (0, p)
  | Prod.snd _ _ p => some (1, p)
  | _ => none

/-- The hole that the value `e` of a goal `PureRefinement c e P R` demands: `?x` for `e := ?x`, and `?x` after
the assignment `?a := (?x, ?y)` for `e := ?a.1`. -/
partial def demandHole? (e : Expr) : SymM (Option Expr) := do
  let some e ← go e | return none
  return if e.getAppFn.isMVar then some e else none
where
  go (e : Expr) : SymM (Option Expr) := do
    let some (i, p) := pairProj? e | return some e
    let some p ← go p | return none
    let p ← if ← pure p.isMVar <&&> isPairHole p.mvarId! then openPairHole p.mvarId! else pure p
    let_expr Prod.mk _ _ a b := p | return none
    return some (if i == 0 then a else b)

/-- Solve `e = v` for a hole `e`, or for a hole `?g` at a pattern without keys: for
`?g (a, b) = b + a`, assign `?g := fun x => x.2 + x.1`. -/
def assignValue (e v : Expr) : SymM Bool := do
  let xs := e.getAppArgs
  if xs.isEmpty then return ← isDefEqS e v
  let .mvar h := e.getAppFn | return false
  unless (← h.getKind) matches .natural do return false
  let some p ← holePattern? h xs | return false
  unless p.keys.isEmpty do return false
  let some (doms, _, clause) ← mkClause? h xs p | return false
  let f ← shareCommon (← Meta.mkLambdaFVars (p.vars.map (·.2)) v)
  let lctx := (← h.getDecl).lctx
  if f.hasAnyFVar (!lctx.contains ·) then throwRunVariable f
  clause.cell.mvarId!.assign f
  h.assign (← mkHoleValue doms clause.body)
  return true

/-- Assign the holes at a pattern in the equations of the conjunction `φ`: for `?h a b = b + 1`, assign
`?h := fun a b => b + 1`. An equation whose other side has a variable that `?h` cannot read stays. -/
partial def assignEquations (φ : Expr) : SymM Unit := do
  match_expr φ with
  | And φ ψ => assignEquations φ; assignEquations ψ
  | Eq _ a b => unless ← go a b do discard <| go b a
  | _ => return
where
  go (e v : Expr) : SymM Bool := do
    let e ← instantiateMVarsS e
    let v ← instantiateMVarsS v
    let .mvar h := e.getAppFn | return false
    let lctx := (← h.getDecl).lctx
    if v.hasAnyFVar fun x => !lctx.contains x && !e.hasAnyFVar (· == x) then return false
    if v.hasAnyMVar (· == h) then return false
    assignValue e v

/-- Close the goal `PureRefinement cv ?av P_goal Q`. The rules create their metavariables in the
context of the goal, so the solver runs at fresh holes for the abstract value, the precondition and an
open relation `Q`, and unifies their solutions with the goal. The precondition and the abstract value are
simplified with the `simp` methods of the run. The solution's precondition `P` meets `P_goal` by
the consequence rule `PureRefinement.weaken_pre`: when `P_goal` is not `P`, the premise
`hpre : P_goal → P` is a new goal. If the abstract value `av'` of the goal is an unassigned
metavariable, a component of one, or a metavariable at a pattern, the solver assigns `av` to it
(`demandHole?`, `assignValue`). Otherwise the solution meets `av'` by
`PureRefinement.of_abs_eq`, with the new goal `av = av'`.
Throws if no rule abstracts a subterm of `cv`. -/
def solvePureRefinement (scope : Lean.Elab.Tactic.VCGen.Scope) (env : PureEnv) (goal : MVarId) :
    VCGenM (List MVarId) := do
  let goal ← elimTopPre goal
  goal.withContext do
    let type ← instantiateMVarsS (← goal.getType)
    let head := type.getAppFn
    let mut args := type.getAppArgs
    let mut (T₀, R₀) := (args[1]!, args[5]!)
    if R₀.isMVar then
      if T₀.isMVar then T₀ ← shareCommon (← mkFreshExprMVar (← Sym.inferType T₀))
      R₀ ← shareCommon (← mkFreshExprMVar
        (← mkForallS `c .default args[0]! (← mkForallS `a .default T₀ (← mkSortS .zero))))
    let av₀ ← shareCommon (← mkFreshExprMVar T₀)
    let P₀ ← shareCommon (← mkFreshExprMVar (mkSort .zero))
    let aux ← shareCommon (← mkFreshExprMVar (← mkAppNS head #[args[0]!, T₀, args[2]!, av₀, P₀, R₀]))
    let vs ← valueScope (← instantiateMVarsS args[3]!)
    if let some t ← solveCore scope (distillPureExt.getState (← getEnv)) env vs aux.mvarId! then
      throwError "distill: no `@[distill_pure]` rule abstracts{indentExpr t}"
    let (T, R) := (← instantiateMVarsS T₀, ← instantiateMVarsS R₀)
    unless (← isDefEqS args[1]! T) && (← isDefEqS args[5]! R) do
      throwError "distill: the relation{indentExpr R}\nof{indentExpr args[2]!}\nis out of scope"
    args ← args.mapM (instantiateMVarsS ·)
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
    let assigned ← if let some h ← demandHole? av' then assignValue h av else pure false
    unless assigned do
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

/-- Close a verification condition `a = b` between terms without holes that are definitionally equal
with reducible unfolding, such as `ForInStep.done a = ForInStep.done (a.1, a.2)`. -/
def closeByRefl (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let_expr f@Eq α a b := type | return false
  if type.hasExprMVar then return false
  unless ← withReducible <| Meta.isDefEq a b do return false
  goal.assign (mkApp2 (mkConst ``Eq.refl f.constLevels!) α a)
  return true

/-- Close a verification condition `Q c x` with the rule `PureRefinement.rel hx` of an entry `hx` of
`env`, or of a component of a pair with an entry. -/
def closeByEntry (env : PureEnv) (goal : MVarId) : VCGenM Bool := goal.withContext do
  let type ← instantiateMVarsS (← goal.getType)
  for r in Sym.getMatch (← getMCtx) env.rels type do
    if let .goals gs ← r.rule.apply goal then
      if ← gs.allM (·.isAssigned) then return true
  unless type.isApp && type.appFn!.isApp do return false
  let some (entry, h) ← env.pairEntry? (← valueScope type.appArg!) type.appFn!.appArg! | return false
  let args := entry.getAppArgs
  unless ← isDefEqS type (← betaS args[5]! #[args[2]!, args[3]!]) do return false
  goal.assign (← mkAppNS (← mkConstS ``Distillery.PureRefinement.rel entry.getAppFn.constLevels!)
    #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!, h])
  return true

end Distillery.Tactic.Distill
