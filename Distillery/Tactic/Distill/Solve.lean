/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Elab/Tactic/VCGen/Solve.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

public import Distillery.Tactic.Distill.Shim
public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Simp
public import Lean.Elab.Tactic.VCGen.RuleCache
public import Distillery.Tactic.Distill.RuleCache
public import Distillery.Tactic.Distill.PureRefinement
public import Lean.Elab.Tactic.VCGen.Entails
public import Lean.Elab.Tactic.VCGen.JoinPoint
public import Distillery.Tactic.Distill.JoinPoint
public import Distillery.Tactic.Distill.Vendor.SymUnify
public import Lean.Elab.Tactic.VCGen.BinderName
public import Lean.Meta.Sym.InstantiateS
public import Lean.Meta.Sym.Simp.App
public import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.MaxFVar
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.LitValues
import Lean.Meta.Sym.InstantiateMVarsS
public import Lean.Meta.Tactic.Grind.NormSymProcs
public import Lean.Meta.Sym.Simp.Simproc

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen.SpecAttr
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen

/-!
The main `solve` step. Runs once per worklist iteration and either fully
decomposes the current goal into subgoals, or reports why no further
progress is possible (`SolveResult`).
-/


/-- The reason why no further VC generation progress is possible on the current goal. -/
public inductive SolveResult.StopReason where
  /-- Out of fuel. -/
  | outOfFuel
  /-- `until <pat>` matched. -/
  | untilPatternMatched (m : Expr)
  /-- The target was not of the form `pre ⊑ rhs`. -/
  | noEntailment (target : Expr)
  /-- The target was of the form `pre ⊑ rhs`, but we couldn't make further progress. -/
  | noProgress (pre rhs : Expr)
  /-- No spec applicable to the program `e` in `pre ⊑ wp e post eposts s₁ ... sₙ` was found; `thms`
  are the candidates that were tried. Reached only when `errorOnMissingSpec` is `false`. -/
  | noSpecFound (e : Expr) (monad : Expr) (thms : Array SpecTheorem)

/-- The result of one `solve` step of VC generation. -/
public inductive SolveResult where
  /-- Successfully decomposed the goal. These are the subgoals, sharing `scope`. -/
  | goals (scope : Scope) (subgoals : List MVarId)
  /-- No further progress possible; emit the current goal as a VC. -/
  | stop (reason : SolveResult.StopReason)

partial def isDuplicable (env : Environment) (e : Expr) : Bool := match e with
  | .bvar .. | .mvar .. | .fvar .. | .const .. | .lit .. | .sort .. => true
  | .mdata _ e | .proj _ _ e => isDuplicable env e
  | .lam .. | .forallE .. | .letE .. => false
  | .app .. => e.isAppOf ``OfNat.ofNat || (Sym.getBitVecValue? e).run.isSome
    || (Sym.getCharValue? e).run.isSome || Id.run do
      let .const c _ := e.getAppFn | return false
      let some (.ctorInfo ctor) := env.find? c | return false
      let some (.inductInfo ind) := env.find? ctor.induct | return false
      unless isStructure env ctor.induct && !ind.isRec do return false
      unless e.getAppNumArgs == ctor.numParams + ctor.numFields do return false
      return (e.getAppArgs.extract ctor.numParams).all (isDuplicable env)

/-- Strip an annotation, such as the `noImplicitLambda` metadata a tactic `have`/`let`/`suffices`
leaves on the goal, so later strategies and the backward rules they invoke see the bare target. -/
def consumeMData? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  unless target.isMData do return none
  return some (← goal.replaceTargetDefEqFast target.consumeMData)

/-- Apply the backward rule `rule` of a `@[vcgen_rintro]` rule to `goal`. The types of the new goals
are instantiated, so that the rule parameter `G` is beta-reduced at its arguments. -/
def applyRIntroRule (goal : MVarId) (rule : BackwardRule) : VCGenM (Option (List MVarId)) := do
  let .goals gs ← rule.apply goal | return none
  some <$> gs.mapM fun g => do
    let ty ← g.getType
    let ty' ← instantiateMVarsS ty
    if isSameExpr ty ty' then return g
    g.replaceTargetDefEqFast ty'

/-- Strategy 1a: apply the first of the `@[vcgen_rintro]` rules `entries`, in priority order, that
applies to the target of `goal`. -/
def applyRIntroRules (goal : MVarId) (entries : Array RIntroEntry) :
    VCGenM (Option (List MVarId)) := do
  for entry in entries.insertionSort (·.prio > ·.prio) do
    if let some gs ← applyRIntroRule goal (← mkBackwardRuleForRIntroCached entry) then
      trace[Elab.Tactic.Do.vcgen] "Applied rintro rule {entry.declName}"
      return some gs
    trace[Elab.Tactic.Do.vcgen] "Rintro rule {entry.declName} does not apply"
  return none

/-- Record in `scope.eqs` the hypotheses `h : x = t` and `h : t = x` for a local `x` and a term `t`
that is no variable among the local declarations of `goal` from index `start` on, and in
`scope.substs` the hypotheses `h : x = t` whose `x` no other local mentions, if `subst` holds. -/
def recordEqs (scope : Scope) (goal : MVarId) (start : Nat) (subst : Bool) : VCGenM Scope :=
    goal.withContext do
  let lctx ← getLCtx
  let scope' := lctx.foldl (start := start) (init := scope) fun scope d =>
    match fvarEq? d.type with
    | some (xId, t) =>
      -- An entry `x ↦ y` for a variable `y` reduces no matcher, and it would replace `x ↦ some 3`.
      let scope := if t.isFVar then scope else
        { scope with eqs := scope.eqs.insert xId (t, d.fvarId) }
      let start := (lctx.find? xId).elim 0 (·.index + 1)
      let mentioned := lctx.foldl (start := start) (init := false) fun b d' => b ||
        d'.fvarId != d.fvarId && (d'.type.containsFVar xId || d'.value?.any (·.containsFVar xId))
      -- A metavariable in `t` can later be assigned a term that mentions `x`.
      if !subst || mentioned || t.hasMVar then scope
      else { scope with substs := scope.substs.insert xId (t, d.fvarId) }
    | none => Id.run do
      let_expr Eq _ t x := d.type | return scope
      let .fvar xId := x | return scope
      if t.containsFVar xId then return scope
      return { scope with eqs := scope.eqs.insert xId (t, d.fvarId) }
  return scope'

/-- A goal for dead code: its proof is discarded, and it serves the synthesis of its open holes.
`aValue` and `value` are the abstract and the concrete result types of the program that dropped the
postcondition. -/
structure DeadCandidate where
  goal : MVarId
  holes : Array MVarId
  aValue : Expr
  value : Expr

/-- The dead-code goals of the run. The driver runs a candidate after the worklist is empty, if one
of its holes is still open: another branch can reach the hole first. -/
initialize deadCandidatesExt : SymExtension (Array DeadCandidate) ← registerSymExtension (pure {})

/-- The open natural metavariables of `e`, the holes of an abstract program among them. -/
def openHoles (e : Expr) : VCGenM (Array MVarId) := do
  (← getMVars (← instantiateMVarsS e)).filterM fun m => do
    return (← m.getKind) matches .natural && !(← m.isAssigned)

/-- The abstract and the concrete result types of the program of the goal `∀ ys, pre ⊑ rhs` or
`∀ ys, ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`: those of the outermost `wrp` in `rhs`, or those of the triple. `wrp` and
`Refinement` take the arguments `CProg AProg CVal AVal` first. -/
def programResultTypes? (e : Expr) : Option (Expr × Expr) := do
  let B := e.getForallBody
  let rhs := if B.isAppOfArity ``PartialOrder.rel 4 then B.appArg! else B
  let e ← rhs.find? fun e => (isWRPApp? e).isSome || e.isAppOfArity ``Distillery.Refinement 23
  let (value, aValue) := (e.getArg! 2, e.getArg! 3)
  if value.hasLooseBVars || aValue.hasLooseBVars then none
  return (aValue, value)

/-- Record the goal `ty` of dead code, if it has a program and open holes. -/
def recordDead (ty : Expr) : VCGenM Unit := do
  let some (aValue, value) := programResultTypes? ty | return
  let holes ← openHoles ty
  if holes.isEmpty then return
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon ty) `dead
  deadCandidatesExt.modifyState (·.push { goal := g.mvarId!, holes, aValue, value })
  trace[Elab.Tactic.Do.vcgen] "dead branch {ty}"

-- A goal `∀ ys, B` that the simplification of its hypotheses closes is dead code. The run distills
-- `B` without the propositions among `ys`. For `true = false → ⊤ ⊑ wrp γ y ?ay Q E s`, the
-- dead-code goal is `⊤ ⊑ wrp γ y ?ay Q E s`.
def recordVacuous (target : Expr) : VCGenM Unit := do
  let some ty ← forallTelescope target fun ys B => do
      let xs ← ys.filterM fun y => return !(← Meta.isProp (← y.fvarId!.getType))
      if xs.size == ys.size then return none
      let ty ← mkForallFVarsS xs B
      if ty.hasAnyFVar fun x => ys.any (·.fvarId! == x) then return none
      return some ty
    | return
  recordDead ty

/-- Introduce `n` binders of the target of `goal`. A binder type `Whole T` becomes `T`. -/
def introsWholeN (goal : MVarId) (n : Nat) : VCGenM MVarId := do
  let rec strip (e : Expr) : Nat → SymM Expr
    | 0 => return e
    | n + 1 => do
      match e with
      | .forallE x d b bi =>
        let d := if d.isAppOfArity ``Whole 1 then d.appArg! else d
        mkForallS x bi d (← strip b n)
      | .letE x t v b nondep => mkLetS x t v (← strip b n) nondep
      | _ => return e
  let target ← goal.getType
  let target' ← strip target n
  let goal ← if isSameExpr target target' then pure goal else goal.replaceTargetDefEqFast target'
  introsHygienicN goal n

/-- Strategy 1: simp the target, then introduce its binders. One pass over the binders matches each
`∀` binder against the `@[vcgen_rintro]` rules once. A matching rule destructures the binder, and
the binders between two matches are introduced at once. No rule matches a binder of type `Whole T`.
The introduced equations `x = t` are recorded in `Scope.eqs`, and in `Scope.substs` if `subst`
holds. -/
def forallIntro? (scope : Scope) (oldGoal : MVarId) (target : Expr) (subst := false) :
    VCGenM (Option (Scope × List MVarId)) := do
  unless target.isForall do return none
  let oldGoal ← instantiateBinderDomains oldGoal
  let start := (← oldGoal.getDecl).lctx.numIndices
  let mut goal ← match ← scope.simpGoal Sym.Simp.simpTelescope oldGoal with
    | .closed => recordVacuous (← oldGoal.getType); return some (scope, [])
    | .goal goal => pure goal
    | .noProgress => pure oldGoal
  let rintros := (← read).rintros
  let mut e ← goal.getType
  let mut n := 0
  repeat
    match e with
    | .forallE _ d b _ =>
      let mctx ← getMCtx
      let entries := if d.isAppOfArity ``Whole 1 then #[] else Sym.getMatch mctx rintros e
      unless entries.isEmpty do
        goal ← introsWholeN goal n
        n := 0
        if let some gs ← applyRIntroRules goal entries then
          return some (← recordEqs scope goal start subst, gs)
      n := n + 1
      e := b
    | .letE _ _ _ b _ =>
      n := n + 1
      e := b
    | _ => break
  goal ← introsWholeN goal n
  if goal == oldGoal then
    throwError "Failed to intro forall target {goal}"
  return some (← recordEqs scope goal start subst, [goal])

/-- Strategy 2: zeta-substitute a duplicable top-level `let` in the target, otherwise
introduce it into the local context. -/
def targetLetIntro? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  let .letE name _ val body _ := target | return none
  if isDuplicable (← getEnv) val then
    trace[Elab.Tactic.Do.vcgen] "let-zeta-dup: {name}"
    return some (← goal.replaceTargetDefEqFast (← Sym.instantiateRevBetaS body #[val]))
  else
    trace[Elab.Tactic.Do.vcgen] "let-intro: {name}"
    return some (← introsHygienic goal)

/-- Strategy 3: unfold a `Triple` target into the underlying lattice entailment. -/
def tripleUnfold? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  unless target.isAppOf ``Distillery.Refinement do return none
  return some (← unfoldRefinement goal)

/-- Strategy 3b: turn a bare `wp` application target (a `Prop`) into `⊤ ⊑ wp …`. Entry-point
goals produced by the `of_run_eq_wp` lemmas have this shape. -/
def bareWPToLe? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  let some _ := isWRPApp? target | return none
  let newTarget ← mkAppM ``PartialOrder.rel #[← mkAppOptM ``Lean.Order.top #[mkSort 0, none], target]
  let newTarget ← shareCommon newTarget
  let g ← liftMetaM <| mkFreshExprSyntheticOpaqueMVar newTarget
  goal.assign (mkApp2 (mkConst ``Lean.Order.of_top_le_prop) target g)
  return some g.mvarId!

/-- Strategy 4: close a reflexive entailment `pre ⊑ pre` by applying `PartialOrder.rel_refl`.
Runs before the precondition lift so a spec handoff `pre ⊑ specPre` closes by unification rather
than an assumption search. The pattern matcher keeps synthetic-opaque invariant holes rigid, so
`⊤ ⊑ ?inv args` is left untouched. -/
def rfl? (goal : MVarId) : VCGenM (Option (List MVarId)) := do
  let .goals gs ← (← read).backwardRules.refl.apply goal | return none
  trace[Elab.Tactic.Do.vcgen] "Solved by rfl {goal}"
  return some gs

/-- The most recently lifted pure precondition (cached in `Scope.lastLiftedPre?`) whose type is
the same hash-consed expression as `e`, or `none`. Must run in `goal`'s context. -/
def liftedPreFor? (scope : Scope) (e : Expr) : VCGenM (Option LocalDecl) := do
  let some fvarId := scope.lastLiftedPre? | return none
  let some hyp := (← getLCtx).find? fvarId | return none
  unless isSameExpr e hyp.type do return none
  trace[Elab.Tactic.Do.vcgen] "Solved by lifted hypothesis {hyp.userName}"
  return some hyp

/-- Strategy 10: close `pre ⊑ φ` on the `Prop` lattice against the most recently lifted pure
precondition. Runs after lattice decomposition, so `φ` is an opaque proposition rather than a
lattice connective. This is one comparison against one hypothesis, not an assumption search. -/
def liftedHyp? (scope : Scope) (goal : MVarId) (α pre rhs : Expr) :
    VCGenM (Option (List MVarId)) :=
  goal.withContext do
    unless α.isProp do return none
    let some hyp ← liftedPreFor? scope rhs | return none
    goal.assign (← mkAppM ``Lean.Order.le_prop_of_right #[pre, rhs, hyp.toExpr])
    return some []

/-- Close a bare `Prop` residual, such as the subgoal of the `⌜φ⌝` lattice rule, against the
most recently lifted pure precondition. Runs when the target is not a lattice entailment,
just before it would be classified as a VC. -/
def liftedHypBare? (scope : Scope) (goal : MVarId) (target : Expr) :
    VCGenM (Option (List MVarId)) :=
  goal.withContext do
    let some hyp ← liftedPreFor? scope target | return none
    goal.assign hyp.toExpr
    return some []

/-- Replace the `i`-th argument of the application `e`, which has `n` arguments. -/
def setAppArg (e : Expr) (i n : Nat) (v : Expr) : Expr :=
  match e with
  | .app f a => if n == i + 1 then e.updateApp! f v else e.updateApp! (setAppArg f i (n-1) v) a
  | _ => e

/-- Instantiate an assigned metavariable in the program of the `wp` application `rhs`. -/
def instantiateWPProg? (rhs : Expr) : VCGenM (Option Expr) := do
  unless rhs.hasMVar do return none
  let n := rhs.getAppNumArgs
  unless n > 7 && rhs.getAppFn.isConstOf ``Std.WP.wp do return none
  let prog := rhs.getArg! WRPApp.progIdx n
  let prog' ← instantiateMVarsIfMVarAppS prog
  if isSameExpr prog prog' then return none
  return some (← shareCommon (setAppArg rhs WRPApp.progIdx n prog'))

/-- Reduce the head of `e` with `reduceHead?`. A `match` on a pair variable `c` reduces by the η rule
of pairs to its alternative at the kernel projections of `c`, which become `c.1` and `c.2`. -/
def reduceHeadFold? (e : Expr) : VCGenM (Option Expr) := do
  let some e' ← reduceHead? e | return none
  unless e.getAppFn.isConst && (e'.find? (·.isProj)).isSome do return some e'
  return some (← shareCommonInc (← Sym.foldProjs e'))

/-- Instantiate assigned head metavariables in the goal's entailment, so the shape tests in the
following steps see the assigned form. -/
def instantiateGoal? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := do
  let_expr c@PartialOrder.rel α inst pre rhs := target | return none
  let α' ← reduceHead α
  let pre' := (← reduceHeadFold? pre).getD pre
  let rhs' := (← reduceHeadFold? rhs).getD rhs
  let rhs' := (← instantiateWPProg? rhs').getD rhs'
  if isSameExpr α α' && isSameExpr pre pre' && isSameExpr rhs rhs' then return none
  return some (← goal.replaceTargetDefEqFast (← mkAppNS c #[α', inst, pre', rhs']))

/-- Strategy 5: cancel a redundant `P ⊓ ⊤` precondition via `meet_top_le_of_le`, leaving `P ⊑ rhs`.
Such a precondition arises when `himp_complete` splits `⊤ ⊑ a ⇨ b` into `a ⊓ ⊤ ⊑ b`. -/
def stripMeetTopPre? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  let_expr Lean.Order.meet _l _inst _P top := pre | return none
  unless top.isAppOf ``Lean.Order.top do return none
  let .goals [g] ← (← read).backwardRules.meetTop.applyChecked goal
    | throwError "Failed to cancel the `⊓ ⊤` precondition of {goal}"
  return some g

/-- Strategy 5: turn an embedded pure precondition `⌜φ⌝` into the hypothesis `φ`, leaving `⊤` as the
residual precondition. Runs before state-argument introduction, which would otherwise leave `⌜φ⌝`
applied to the introduced arguments. -/
def ofPropPreIntro? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  let_expr CompleteLattice.ofProp _l _inst φ := pre | return none
  if φ.isTrue then return none
  return some (← introPre (← read).backwardRules.ofPropPreIntro goal)

/-- Strategy 5: turn the pure `φ` of a `⌜φ⌝ ⊓ P` precondition into the hypothesis `φ`, leaving
`P ⊑ rhs`. -/
def ofPropMeetPreIntro? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  let_expr Lean.Order.meet _l _inst lhs _rest := pre | return none
  let_expr CompleteLattice.ofProp _l' _inst' _φ := lhs | return none
  return some (← introPre (← read).backwardRules.ofPropMeetPreIntro goal)

/-- Strategy 5: eliminate an `iSup` precondition via `iSup_le`, leaving the pointwise entailment
`∀ i, P i ⊑ rhs` for `∀`-introduction. -/
def iSupPreIntro? (goal : MVarId) (pre : Expr) : VCGenM (Option MVarId) := do
  unless pre.isAppOfArity ``Lean.Order.iSup 4 do return none
  let .goals [g] ← (← read).backwardRules.iSupPreIntro.applyChecked goal
    | throwError "Failed to eliminate the `iSup` precondition of {goal}"
  return some g

/-- Strategy 7: turn a bare `Prop` precondition `φ ⊑ rhs` into the hypothesis `φ` via
`le_of_imp_top_le`, leaving `φ → ⊤ ⊑ rhs`. Runs after `True` and `⊤` preconditions are handled, so
`φ` carries information worth keeping. -/
def barePreIntro? (goal : MVarId) (α pre : Expr) : VCGenM (Option MVarId) := do
  unless α.isProp do return none
  if pre.isAppOf ``Lean.Order.top then return none
  return some (← introPre (← read).backwardRules.propPreIntro goal)

/-- Strategy 7: replace a `True` precondition by `⊤` via `true_le_of_top_le`, or reduce a lifted
`⊤ s₁ … sₙ` precondition (the bare top applied to the state arguments introduced by
`le_of_forall_le`) to the bare `⊤` via a `top_apply` rewrite. Either way the goal follows the `⊤`
path instead of lifting into the local context, and a `⊤`-precondition VC reaches `elimTopPre` in the
bare form that `top_le_prop` can strip. -/
def normalizePreToTop? (goal : MVarId) (pre target : Expr) : VCGenM (Option (List MVarId)) := do
  if pre.isTrue then
    let .goals [g] ← (← read).backwardRules.truePreIntro.applyChecked goal
      | throwError "Failed to apply {.ofConstName ``Lean.Order.true_le_of_top_le} to{indentExpr target}"
    return some [g]
  if let some g ← reduceTopAppliedPre? goal target pre then
    return some [g]
  return none

/-- Rewrite `goal`'s target `b s₁ … sₙ ⊑ rhs` to `b' ⊑ rhs`. Here `b` is the head of `pre` with its
first `numBase` arguments, and `n` steps `pointwise σ τ τCL x : c x = c'` from `c : σ → τ` to
`c' : τ` lead from `b` to `b'`. -/
@[inline] def reducePointwiseAppliedPre? (goal : MVarId) (target pre : Expr) (numBase : Nat)
    (pointwise : Expr → Expr → Expr → Expr → SymM Expr) : SymM (Option MVarId) := do
  unless pre.getAppNumArgs > numBase do return none
  let args := pre.getAppArgs
  let some carrier := args[0]? | return none
  let some instTop := args[1]? | return none
  -- `base` is the unapplied lifted element; `pre = base s₁ … sₙ`.
  let base := mkAppN pre.getAppFn (args.extract 0 numBase)
  -- Fold `pointwise` over the excess arguments: `acc : base s₁ … sᵢ = curBare`.
  let mut acc := mkApp2 (mkConst ``Eq.refl [← Sym.getLevel carrier]) carrier base
  let mut curApp := base   -- `base s₁ … sᵢ`, the LHS of `acc`
  let mut curBare := base  -- the RHS of `acc`
  let mut curTy := carrier
  let mut curCL := instTop
  for x in args.extract numBase args.size do
    let .forallE _ σ τ _ ← instantiateMVarsIfMVarAppS curTy | return none
    if τ.hasLooseBVars then return none
    unless curCL.isAppOf ``Lean.Order.instCompleteLatticePi do return none
    let .lam _ _ τCL _ := curCL.appArg! | return none
    let uσ ← Sym.getLevel σ
    let uτ ← Sym.getLevel τ
    -- `pw : curBare x = newBare`
    let pw ← pointwise σ τ τCL x
    let some (_, _, newBare) := (← Sym.inferType pw).eq? | return none
    -- `cf : curApp x = curBare x` (congrFun acc x), then `acc : curApp x = newBare`.
    let cf := mkApp6 (mkConst ``congrFun [uσ, uτ]) σ (.lam `x σ τ .default) curApp curBare acc x
    acc := mkApp6 (mkConst ``Eq.trans [uτ]) τ (mkApp curApp x) (mkApp curBare x) newBare cf pw
    curApp := mkApp curApp x
    curBare := newBare
    curTy := τ
    curCL := τCL
  -- `acc : pre = curBare`; lift through `· ⊑ rhs` and replace the target.
  let relArgs := target.getAppArgs
  let some α := relArgs[0]? | return none
  let some inst := relArgs[1]? | return none
  let some rhs := relArgs[3]? | return none
  let uα ← Sym.getLevel α
  -- `f := (· ⊑ rhs) : α → Prop`
  let f := Expr.lam `p α (mkApp4 target.getAppFn α inst (.bvar 0) rhs) .default
  let eqProof := mkApp6 (mkConst ``congrArg [uα, .succ .zero]) α (mkSort .zero) pre curBare f acc
  let newTarget := mkApp4 target.getAppFn α inst curBare rhs
  return some (← goal.replaceTargetEq newTarget eqProof)

/-- Reduce a precondition `(⌜φ⌝ : σ₁ → … → σₙ → τ) s₁ … sₙ` to `(⌜φ⌝ : τ)`. -/
def reduceOfPropAppliedPre? (goal : MVarId) (target pre : Expr) : SymM (Option MVarId) := do
  unless pre.isAppOf ``Lean.Order.CompleteLattice.ofProp do return none
  let some φ := pre.getAppArgs[2]? | return none
  reducePointwiseAppliedPre? goal target pre 3 fun σ τ τCL x => do
    -- `(⌜φ⌝ : σ → τ) x = (⌜φ⌝ : τ)`
    return mkApp5 (mkConst ``Lean.Order.CompleteLattice.ofProp_apply [← decLevel (← Sym.getLevel τ),
      ← decLevel (← Sym.getLevel σ)]) σ τ τCL φ x

/-- `MatcherApp.toExpr` with the `SymM` builders, so that the application shares its parts. -/
def _root_.Lean.Meta.MatcherApp.toExprS (m : MatcherApp) : SymM Expr := do
  mkAppNS (← mkConstS m.matcherName m.matcherLevels.toList)
    (m.params ++ #[m.motive] ++ m.discrs ++ m.alts ++ m.remaining)

/-- Reduce the matcher application `e` with a hypothesis `x = t` or `t = x` of `scope.eqs` for one of
its discriminants `x`, when the matcher reduces once `t` replaces `x`. Returns the reduct `e'` and a
proof of `e = e'`. -/
def reduceMatchByEq? (scope : Scope) (splitInfo : Lean.Elab.Tactic.Do.SplitInfo) (e : Expr) :
    VCGenM (Option (Expr × Expr)) := do
  let .matcher matcherApp := splitInfo | return none
  if scope.eqs.isEmpty || splitInfo.resTy.isNone then return none
  for h : i in [:matcherApp.discrs.size] do
    let x := matcherApp.discrs[i]
    let .fvar xId := x | continue
    let some (t, hId) := scope.eqs.get? xId | continue
    let withDiscr (d : Expr) : MatcherApp := { matcherApp with discrs := matcherApp.discrs.set! i d }
    let some e' ← reduceHead? (← (withDiscr t).toExprS) | continue
    let xTy ← Sym.inferType x
    let eTy ← Sym.inferType e
    let f := mkLambda `x .default xTy (withDiscr (.bvar 0)).toExpr
    let u ← Sym.getLevel xTy
    let_expr Eq _ lhs _ := ← hId.getType | continue
    let h := if lhs == x then .fvar hId else mkApp4 (mkConst ``Eq.symm [u]) xTy t x (.fvar hId)
    let prf := mkApp6 (mkConst ``congrArg [u, ← Sym.getLevel eTy]) xTy eTy x t f h
    return some (e', prf)
  return none

/-- Rewrite the target `C a` of `goal` to `target'`, which is `C a'`, by `congrArg C prf`, where
`prf : a = a'` and `C : α → Prop`. -/
def replaceTargetCongr (goal : MVarId) (α a a' C target' prf : Expr) : VCGenM MVarId := do
  let target ← goal.getType
  let g' ← liftMetaM <| mkFreshExprSyntheticOpaqueMVar target' (← goal.getTag)
  let hEq := mkApp6 (mkConst ``congrArg [← Sym.getLevel α, Level.one]) α (mkSort Level.zero) a a' C prf
  goal.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) target target' hEq g')
  return g'.mvarId!

/-- The binder domains of the first `n` binders of `ty`, when none of them depends on an earlier
one and the type after them depends on none of them. -/
def nonDependentDomains? (ty : Expr) (n : Nat) : Option (Array Expr) :=
  go ty n #[]
where
  go (ty : Expr) : Nat → Array Expr → Option (Array Expr)
    | 0, acc => some acc
    | n+1, acc => do
      let .forallE _ d b _ := ty | none
      if b.hasLooseBVars then none
      go b n (acc.push d)

/-- Strategies 5 and 8: split an `ite`/`dite`/`cond`/match application in the precondition (when
`inPre`) or on the right-hand side of `pre ⊑ rhs`. -/
def assertionMatch? (scope : Scope) (goal : MVarId) (target : Expr) (inPre : Bool) :
    VCGenM (Option (List MVarId)) := do
  let_expr c@PartialOrder.rel α inst pre rhs := target | return none
  let e := if inPre then pre else rhs
  let some splitInfo ← liftMetaM <| Lean.Elab.Tactic.Do.getSplitInfo? e | return none
  if let some (e', prf) ← reduceMatchByEq? scope splitInfo e then
    let target' ← if inPre then mkAppNS c #[α, inst, e', rhs] else mkAppNS c #[α, inst, pre, e']
    let targetC := if inPre then mkApp4 c α inst (.bvar 0) rhs else mkApp4 c α inst pre (.bvar 0)
    return some [← replaceTargetCongr goal α e e' (mkLambda `a .default α targetC) target' prf]
  -- When every discriminant is closed, the `Sym.Simp.reduceControl` simproc of the verification
  -- condition simp set decides the split application.
  unless splitInfo.discriminants.any (·.hasFVar) do return none
  let some resTy := splitInfo.resTy | return none
  let numStates := splitInfo.extraArgs.size
  if (nonDependentDomains? resTy numStates).isNone then return none
  let rel ← mkAppNS c #[α, inst]
  let rule ← mkBackwardRuleForAssertionSplitCached splitInfo rel numStates inPre
  let .goals goals ← Profile.measure (fun _ => "apply split") <|
      rule.applyChecked goal m!"split rule for{indentExpr e}"
    | throwError "Failed to apply split rule for {indentExpr e}"
  return some goals

-- Rewrite `x` to `t` in the target `G` of `goal` by `h : x = t`, if `G` mentions `x` and not `h`.
def substLiftedEq (goal : MVarId) (x : FVarId) (t : Expr) (h : FVarId) : VCGenM MVarId :=
    goal.withContext do
  let G ← goal.getType
  let some maxFVarId ← getMaxFVar? G | return goal
  let decl ← x.getDecl
  if (← maxFVarId.getDecl).index < decl.index then return goal
  let xe ← mkFVarS x
  let body ← abstractFVarsRange G 0 #[xe, ← mkFVarS h, xe]
  unless body.looseBVarRange == 1 do return goal
  let u ← Sym.getLevel decl.type
  let motive ← mkLambdaS decl.userName .default decl.type body
  let k ← shareCommon (← mkFreshExprSyntheticOpaqueMVar (← instantiateRevBetaS body #[t]))
  let kPrf := mkLambda `h .default (← h.getType) k
  goal.assign (mkApp6 (mkConst ``Lean.Sym.imp_subst [u]) decl.type xe t motive kPrf (mkFVar h))
  trace[Elab.Tactic.Do.vcgen] "subst: {xe} := {t}"
  return k.mvarId!

/-- Introduce the hypothesis `φ` of the goal `φ → rhs` that a precondition-intro rule leaves, and
record the newest local in `Scope.lastLiftedPre?`. -/
def liftPre (scope : Scope) (goal : MVarId) : VCGenM (Scope × List MVarId) := do
  let n := (← goal.getDecl).lctx.numIndices
  let substs := scope.substs
  let mut scope := scope
  let mut g := goal
  -- A `@[vcgen_rintro]` rule such as `And.forall_intro` leaves a `∀` to introduce.
  while (← g.getType).isForall do
    let some (scope', gs) ← forallIntro? scope g (← g.getType) (subst := true)
      | throwError "Failed to intro the lifted precondition of {goal}"
    scope := scope'
    let [g'] := gs | return ({ scope with substs }, gs)
    g := g'
  g ← scope.substs.foldlM (init := g) fun g x (t, h) =>
    if substs.contains x then pure g else substLiftedEq g x t h
  scope := { scope with substs }
  let lctx := (← g.getDecl).lctx
  if lctx.numIndices == n then return (scope, [g])
  return ({ scope with lastLiftedPre? := lctx.lastDecl.map (·.fvarId) }, [g])

/-- Phase 2: drive the precondition of `pre ⊑ rhs` toward `⊤`, lifting any pure content into the
local context so a later spec application sees a `⊤` precondition. In order: cancel a redundant
`⊓ ⊤`; lift an embedded `⌜φ⌝` (before state-argument introduction, which would otherwise leave
`⌜φ⌝` applied to the introduced state); lift the guard of a `⌜φ⌝ ⊓ P`; eliminate an `iSup`;
split an `ite`/`dite`/`cond`/match; introduce excess state arguments; drop a `True` precondition;
reduce a `⌜φ⌝` applied to state arguments to `⌜φ⌝`; lift a bare `Prop` precondition.
Returns the updated scope, recording any lifted hypothesis. -/
def normalizePre? (scope : Scope) (goal : MVarId) (α pre target : Expr) :
    VCGenM (Option (Scope × List MVarId)) := do
  if let some g ← stripMeetTopPre? goal pre then
    return some (scope, [g])
  if let some g ← ofPropPreIntro? goal pre then
    return some (← liftPre scope g)
  if let some g ← ofPropMeetPreIntro? goal pre then
    return some (← liftPre scope g)
  if let some g ← iSupPreIntro? goal pre then
    return some (scope, [g])
  if let some gs ← assertionMatch? scope goal target (inPre := true) then
    return some (scope, gs)
  if let some goal' ← introsExcessArgs goal then return some (scope, [goal'])
  if let some gs ← normalizePreToTop? goal pre target then
    return some (scope, gs)
  if let some g ← reduceOfPropAppliedPre? goal target pre then
    return some (scope, [g])
  if let some g ← barePreIntro? goal α pre then
    return some (← liftPre scope g)
  return none

/-- Replace the right-hand side of the entailment in `goal`'s target with `rhs` (which must be
definitionally equal). -/
def replaceRhsDefEq (goal : MVarId) (rhs : Expr) : VCGenM MVarId := do
  let target ← goal.getType
  let relArgs := target.getAppArgs
  goal.replaceTargetDefEqFast (← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) rhs))

/-- Replace the program in `goal`'s target with `prog` (which must be definitionally equal). -/
def replaceProgDefEq (goal : MVarId) (info : WRPApp) (prog : Expr) :
    VCGenM MVarId := do
  let wp ← mkAppNS info.head <| info.args.set! WRPApp.progIdx prog
  replaceRhsDefEq goal (← mkAppNS wp info.excessArgs)

/-- Put `let name : type := val; body` in front of the entailment in `goal`'s target, where `body` is
the new right-hand side of the entailment, and introduce it as a local definition. -/
def introLet (goal : MVarId) (name : Name) (type val body : Expr) (nondep : Bool) :
    VCGenM (FVarId × MVarId) := do
  trace[Elab.Tactic.Do.vcgen] "let-intro: {name}"
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let target ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) body)
  let goal ← goal.replaceTargetDefEqFast (.letE name type val target nondep)
  let name ← if isProgramName name then pure name else Meta.mkFreshBinderNameForTactic name
  let .goal decls goal' ← Sym.intros goal #[name]
    | throwError "Failed to intro the `let` {name}"
  return (decls[0]!, goal')

/-- Simplify the value `val` of `goal`'s target `pre ⊑ have name : type := val; body` with
`runSimp`. Returns the new goal and the simplified value. The value of a dependent `let`
(`nondep = false`) stays as written, since `body` can depend on it definitionally. -/
def simpHaveValue (scope : Scope) (goal : MVarId) (name : Name) (type val body : Expr) (nondep : Bool) :
    VCGenM (MVarId × Expr) := do
  unless nondep do return (goal, val)
  let .step val' h .. ← runSimp scope Sym.Simp.simp val | return (goal, val)
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let rel ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) body)
  let target' ← mkAppNS target.getAppFn
    (relArgs.set! (relArgs.size - 1) (← mkHaveS name type val' body))
  let u ← Sym.getLevel type
  let h := mkApp6 (mkConst ``have_val_congr' [u, 1]) type (mkSort 0) val val' (.lam name type rel .default) h
  let .goal goal ← (Sym.Simp.Result.step target' h).toSimpGoalResult goal | return (goal, val)
  return (goal, val')

/-- Strip an `mdata` wrapper (such as the `save_info` annotation left by spec elaboration)
from the program in `goal`'s target, so the remaining strategies see the bare term. -/
def wpConsumeMData? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := do
  let .mdata .. := info.prog | return none
  return some (← replaceProgDefEq goal info info.prog.consumeMData)

def wpReduceHead? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := do
  let some prog ← reduceHeadFold? info.prog | return none
  return some (← replaceProgDefEq goal info prog)

/-- Reduce the head of a given abstract program, and substitute the `let` and `have` at its head. The
abstract program `have i := a.1; if i < n then …` becomes `if a.1 < n then …`. -/
def wpReduceAbs? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := do
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let abs' ← match abs.getAppFn with
    | .mvar _ => return none
    | .letE _ _ val body _ => mkAppRevS (← Sym.instantiateRevBetaS body #[val]) abs.getAppRevArgs
    | _ =>
      let some abs' ← reduceHeadFold? abs | return none
      pure abs'
  return some (← setAbs goal info abs')

/-- Strategy 11a: introduce or zeta-substitute a `let` from the program head. Under `+jp`, an
introduced join point is registered, which adds the goal for its RHS. -/
def wpLet? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (Scope × List MVarId)) := do
  let .letE name type val body nondep := info.prog.getAppFn | return none
  let appArgs := info.prog.getAppRevArgs
  let val ← reduceHead val
  if isDuplicable (← getEnv) val then
    trace[Elab.Tactic.Do.vcgen] "let-zeta-dup: {name}"
    let body' ← Sym.instantiateRevBetaS body #[val]
    return some (scope, [← replaceProgDefEq goal info (← mkAppRevS body' appArgs)])
  let wp ← mkAppNS info.head <| info.args.set! WRPApp.progIdx (← mkAppRevS body appArgs)
  let (jp, goal) ← introLet goal name type val (← mkAppNS wp info.excessArgs) nondep
  if appArgs.isEmpty then
    if let some r ← registerJoinPoint scope goal jp val info then
      return some r
  return some (scope, [goal])

/-- Strategy 6: substitute or introduce a `let` or `have` at the head of the right-hand side of
`pre ⊑ rhs`. A spec precondition `fun s => have v := e s; P v s` gives such a right-hand side. The
value of a `have` is simplified first. -/
def rhsLet? (scope : Scope) (goal : MVarId) (rhs : Expr) : VCGenM (Option MVarId) := do
  let .letE name type val body nondep := rhs | return none
  let (goal, val) ← simpHaveValue scope goal name type (← reduceHead val) body nondep
  if isDuplicable (← getEnv) val then
    trace[Elab.Tactic.Do.vcgen] "let-zeta-dup: {name}"
    return some (← replaceRhsDefEq goal (← Sym.instantiateRevBetaS body #[val]))
  return some (← introLet goal name type val body nondep).2

/-- Simplify the arguments in `[start, stop)` of the `wp` application on the right-hand side of the
entailment `target`. -/
def simpWPArgs (start stop : Nat) (target : Expr) : Sym.Simp.SimpM Sym.Simp.Result := do
  match h : target with
  | .app f rhs =>
    let ar ← Sym.Simp.simpAppArgRange rhs start stop
    Sym.Simp.mkCongr target f rhs .rfl ar h
  | _ => return .rfl

/-- Strategy 11b: fold the state arguments of the program's `wp` application, so the symbolic
state a spec application threads through the goal is normalized as it is produced rather than left
to the discharging tactic. Rewrites with `runSimp`; the program, the postcondition and the
precondition are left untouched. -/
def wpSimpStateArgs? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (List MVarId)) := do
  if info.excessArgs.isEmpty then return none
  let start := info.args.size
  match ← scope.simpGoal (simpWPArgs start (start + info.excessArgs.size)) goal with
  | .closed => return some []
  | .goal g => return some [g]
  | .noProgress => return none

/-- The argument `x` of a hole as seen by `fillAbstractHole`: a free variable stays an argument, a
closed term of a subsingleton type (`Unit`, `PUnit`, a proof) is dropped, and a structure
instance whose fields are free variables contributes its fields. -/
inductive HoleArg where
  | keep (x : Expr)
  | drop
  /-- The free variables of a structure instance, each with the projection functions, applied to
  the structure parameters, that read it off the instance, outermost first. -/
  | fields (paths : Array (Array Expr × Expr))

partial def structPaths (x : Expr) : SymM (Option (Array (Array Expr × Expr))) := do
  if x.isFVar then return some #[(#[], x)]
  let .const ctor us := x.getAppFn | return none
  let env ← getEnv
  let some (.ctorInfo cv) := env.find? ctor | return none
  let some info := getStructureInfo? env cv.induct | return none
  let ps := x.getAppArgs.extract 0 cv.numParams
  let fs := x.getAppArgs.extract cv.numParams x.getAppNumArgs
  unless fs.size == cv.numFields && ps.all (!·.hasFVar) do return none
  let mut paths := #[]
  for f in info.fieldNames, a in fs do
    let some p := getProjFnForField? env cv.induct f | return none
    let some sub ← structPaths a | return none
    for (ch, y) in sub do
      paths := paths.push (#[mkAppN (.const p us) ps] ++ ch, y)
  return some paths

def classifyHoleArg (x : Expr) : SymM (Option HoleArg) := do
  if x.isFVar then return some (.keep x)
  if !x.hasFVar && !x.hasMVar then
    let ty ← Sym.inferType x
    if ty.isConstOf ``Unit || ty.isAppOf ``PUnit || (← Sym.inferType ty).isProp then
      return some .drop
    return none
  return (← structPaths x).map .fields

/-- The name of `e` if `e` is a variable with an accessible name that `lctx` does not contain. The
`binderNameHint` of a spec gives such names to the variables that the run introduces. -/
def accessibleName? (lctx : LocalContext) (e : Expr) : MetaM (Option Name) := do
  let .fvar x := e | return none
  let name ← x.getUserName
  return if lctx.contains x || name.hasMacroScopes then none else some name

/-- `true` iff `t` is a right-nested tuple of variables with an `accessibleName?`, such as
`(i, s, o)`. -/
partial def isNamedTuple (lctx : LocalContext) (t : Expr) : MetaM Bool := do
  let_expr Prod.mk _ _ a b := t | return false
  return (← accessibleName? lctx a).isSome &&
    ((← accessibleName? lctx b).isSome || (← isNamedTuple lctx b))

/-- The reads of the variables of the tuple `t` off the variable `x`, in the encoding of the `do`
elaborator: `have i := x.1; have __s := x.2; have s := __s.1; have o := __s.2` for `(i, s, o)`. A
variable is given by its level, the number of binders outside of it. Returns the binders, extended by
the reads, and the levels of the components. -/
partial def tupleReads (t : Expr) (x : Nat) (depth : Nat) (reads : Array (Name × Expr × Expr))
    (levels : Array Nat) : MetaM (Array (Name × Expr × Expr) × Array Nat) := do
  let_expr f@Prod.mk α β a b := t | return (reads, levels)
  let proj (n : Name) (depth : Nat) := mkApp3 (.const n f.constLevels!) α β (.bvar (depth - 1 - x))
  let reads := reads.push (← a.fvarId!.getUserName, α, proj ``Prod.fst depth)
  let levels := levels.push depth
  let depth := depth + 1
  if let .fvar y := b then
    return (reads.push (← y.getUserName, β, proj ``Prod.snd depth), levels.push depth)
  tupleReads b depth (depth + 1) (reads.push (`__s, β, proj ``Prod.snd depth)) levels

/-- Rewrite the hole `?h xs` whose arguments `classifyHoleArg` accepts into `?h' ys`, applied to
the distinct free variables `ys` of `xs`: `?h := fun x₁ … xₙ => ?h' ys'`, where `ys'` reads each
variable off its argument (the argument itself, or a projection of a structure argument). The binder
of an argument with an `accessibleName?` takes this name. For a tuple `(i, o)` that `isNamedTuple`
accepts, the solution binds the reads by these names:
`?h := fun x => have i := x.1; have o := x.2; ?h' i o`. The type of `?h` must not depend on its
arguments. Returns `?h'` and `ys`. -/
def patternHole? (hole : MVarId) (xs : Array Expr) : VCGenM (Option (Expr × Array Expr)) := do
  let mut cls := #[]
  for x in xs do
    let some c ← classifyHoleArg x | return none
    cls := cls.push c
  let ys := cls.foldl (init := #[]) fun acc c => match c with
    | .keep x => acc.push x
    | .drop => acc
    | .fields ps => acc ++ ps.map (·.2)
  unless (ys.toList.map (·.fvarId!)).eraseDups.length == ys.size do return none
  let decl ← hole.getDecl
  let mut ty ← instantiateMVars decl.type
  let mut doms := #[]
  for _ in [0:xs.size] do
    let .forallE nm d body _ := ty | return none
    doms := doms.push (nm, d)
    ty := body
  if ty.hasLooseBVars || doms.any (·.2.hasLooseBVars) then return none
  let mut yTys := #[]
  for y in ys do
    let yTy ← instantiateMVars (← Sym.inferType y)
    if yTy.hasFVar || yTy.hasMVar then return none
    yTys := yTys.push yTy
  let ty' := (ys.zip yTys).foldr (fun (y, yTy) acc => .forallE `y yTy acc .default) ty
  let h' ← mkFreshExprMVarAt decl.lctx decl.localInstances ty'
  let n := xs.size
  let mut reads := #[]
  -- The argument of `?h'` for each variable, as a term at a depth.
  let mut args : Array (Nat → Expr) := #[]
  for i in [0:n], c in cls do
    match c with
    | .keep x =>
      if let some name ← accessibleName? decl.lctx x then
        doms := doms.modify i fun (_, d) => (name, d)
      args := args.push fun depth => .bvar (depth - 1 - i)
    | .drop => pure ()
    | .fields ps =>
      if ← isNamedTuple decl.lctx xs[i]! then
        let (reads', levels) ← tupleReads xs[i]! i (n + reads.size) reads #[]
        reads := reads'
        args := args ++ levels.map fun l depth => .bvar (depth - 1 - l)
      else for (ch, _) in ps do
        args := args.push fun depth => ch.foldl (fun acc p => .app p acc) (.bvar (depth - 1 - i))
  let body := mkAppN h' (args.map (· (n + reads.size)))
  let body := reads.foldr (fun (nm, ty, v) acc => .letE nm ty v acc true) body
  hole.assign (← shareCommon (doms.foldr (fun (nm, d) acc => .lam nm d acc .default) body))
  return some (h', ys)

/-- Generalize the argument `t := xs[i]` of the abstract hole of `goal` to a variable `y` with the
entry `hy : PureRefinement c y True Eq`, if the value solver recorded the solution
`PureRefinement c t True Eq` with a proof `p` in scope: the goal `G[t]` follows from the new goal
`∀ y, PureRefinement c y True Eq → G[y]` at `t` and `p`. Under `Eq`, the entry determines `y = c`,
so the new goal says no more than `G[t]`. `none` without such a solution. -/
def generalizeHoleArg? (goal : MVarId) (info : WRPApp) (xs : Array Expr) (i : Nat) :
    VCGenM (Option MVarId) := goal.withContext do
  let t := xs[i]!
  let some (ty, prf) := (← pureSolutionsExt.getState)[t]? | return none
  let ty ← instantiateMVarsS ty
  unless (ty.getArg! 5).isAppOf ``Eq do return none
  let lctx ← getLCtx
  if (← instantiateMVarsS prf).hasAnyFVar (!lctx.contains ·) || ty.hasAnyFVar (!lctx.contains ·) then
    return none
  let T ← Sym.inferType t
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let abs' ← mkAppNS abs.getAppFn (xs.set! i (← mkBVarS 1))
  let rhs ← mkAppNS (← mkAppNS info.head (info.args.set! (WRPApp.progIdx + 1) abs')) info.excessArgs
  let body ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) rhs)
  let entryTy ← mkAppNS ty.getAppFn (ty.getAppArgs.set! 3 (← mkBVarS 0))
  let newTy ← mkForallS `y .default T (← mkForallS `hy .default entryTy body)
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon newTy) (← goal.getTag)
  goal.assign (mkApp2 g t prf)
  let .goal _ g ← Sym.introN g.mvarId! 2
    | throwError "distill: failed to introduce the argument {t} of an abstract hole"
  trace[Elab.Tactic.Do.vcgen] "generalize the hole argument {t}"
  return some g

/-- Rewrite the argument `i` of the `wrp` application of `goal`, by default the concrete program,
by `hprog : info.args[i] = prog'`. -/
def rewriteProg (goal : MVarId) (info : WRPApp) (prog' hprog : Expr) (i := WRPApp.progIdx) :
    VCGenM MVarId := do
  let prog := info.args[i]!
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let wp ← mkAppNS info.head <| info.args.set! i prog'
  let target' ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) (← mkAppNS wp info.excessArgs))
  let g' ← mkFreshExprSyntheticOpaqueMVar (← shareCommon target') (← goal.getTag)
  let progTy ← Sym.inferType prog
  let w ← Sym.getLevel progTy
  let motive := mkLambda `p .default progTy <|
    mkAppN target.getAppFn (relArgs.set! (relArgs.size - 1)
      (mkAppN (mkAppN info.head (info.args.set! i (mkBVar 0))) info.excessArgs))
  let hTarget := mkApp6 (mkConst ``congrArg [w, 1]) progTy (mkSort 0) prog prog' motive hprog
  goal.assign (mkApp4 (mkConst ``Eq.mpr [0]) target target' hTarget g')
  return g'.mvarId!

/-- Fill an unassigned hole in the abstract program of `goal` with a fresh metavariable `?b` of the
goal's context, which a rule then assigns. A bare hole is assigned `?b`. A hole `?h xs` applied to
distinct free variables gets the delayed assignment `?h xs := ?b`. A hole applied to closed terms
of a subsingleton type, such as `?k ()`, is assigned the constant function `fun _ => ?b`. A hole
whose spine mixes free variables, closed terms of a subsingleton type and structure instances of
free variables, such as `?f () a` or `?f (a, b)`, is solved through the partial inverse of its
spine, as in nested pattern unification (Kovács and Bocquet, WITS 2023): `(a, b)` inverts to the
projections of the bound argument, and a closed subsingleton argument inverts to nothing. The
result is a hole `?h'` applied to the free variables (`patternHole?`), which gets the delayed
assignment. A hole `?F 1` at a closed key of another type waits for its keys
(`wpPostponedHole?`). In every case the goal's abstract program becomes the cell. The frontend
resolves the delayed assignments after the run. Returns the new goal and, for a filled hole, the
hole's declaration, the hole's arguments and `?b`. -/
partial def fillAbstractHole (goal : MVarId) (info : WRPApp) :
    VCGenM (MVarId × Option (MetavarDecl × Array Expr × Expr)) := do
  let mut goal := goal
  let mut filled : Option (MetavarDecl × Array Expr × Expr) := none
  let abs ← instantiateMVarsIfMVarAppS info.abs
  if let .mvar hole := abs.getAppFn then
    let xs := abs.getAppArgs
    let distinct := xs.all (·.isFVar) && (xs.toList.map (·.fvarId!)).eraseDups.length == xs.size
    let closed := xs.all fun x => !x.hasFVar && !x.hasMVar
    if (← hole.getKind) matches .natural && !(← hole.isDelayedAssigned) && (distinct || closed) then
      let b ← shareCommon (← mkFreshExprMVar (← Sym.inferType abs))
      filled := some (← hole.getDecl, if closed then #[] else xs, b)
      if xs.isEmpty then
        hole.assign b
      else if closed then
        let mut ty ← instantiateMVars (← hole.getType)
        let mut doms := #[]
        for _ in [0:xs.size] do
          let .forallE nm d body _ := ty
            | throwError "distill: the hole {mkMVar hole} applied to {xs} has no function type"
          doms := doms.push (nm, d)
          ty := body
        hole.assign <| doms.foldr (fun (nm, d) acc => .lam nm d acc .default) b
      else
        assignDelayedMVar hole xs b.mvarId!
        goal ← setAbs goal info b
    else if (← hole.getKind) matches .natural && !(← hole.isDelayedAssigned) then
      if let some (h', ys) ← patternHole? hole xs then
        let b ← shareCommon (← mkFreshExprMVar (← Sym.inferType abs))
        filled := some (← h'.mvarId!.getDecl, ys, b)
        assignDelayedMVar h'.mvarId! ys b.mvarId!
        goal ← setAbs goal info b
      else if let some i := xs.findIdx? fun x => !x.isFVar && x.hasFVar then
        -- A compound argument `t`, such as the abstract value `x + 1` of a `pure`, becomes a variable
        -- `y` with the entry `PureRefinement c y True Eq` from the value solver's solution for `t`,
        -- and the hole is a pattern again.
        if let some g ← generalizeHoleArg? goal info xs i then
          let some info' := isWRPApp? (← g.getType).appArg! | return (g, none)
          return ← g.withContext (fillAbstractHole g info')
  return (goal, filled)

/-- Give the holes that a rule left in the abstract program of the filled hole `filled` the hole's
context. A rule creates its holes in the goal's context, which also holds the variables that the run
introduced, such as the concrete state or a concrete loop value. The holes of a delayed assignment
`?h xs := ?b` take the context of `?h` extended by `xs`, the scope of a solution of the pattern
`?h xs`. So a later step recognizes a variable of the run as outside of the hole (`outsideHole?`),
and abstracts it through its entry. The maximal free variable of a term with a hole depends on the
hole's context, so the cache of `Sym.getMaxFVar?` starts afresh after a change. -/
def restoreHoleScope (filled : Option (MetavarDecl × Array Expr × Expr)) : VCGenM Unit := do
  let some (decl, xs, b) := filled | return
  -- `?b` has the context of the goal that `fillAbstractHole` filled, which holds `xs`.
  let bLCtx := (← b.mvarId!.getDecl).lctx
  let mut lctx := decl.lctx
  for x in xs do
    let some xd := bLCtx.find? x.fvarId! | return
    let out (e : Expr) := e.hasAnyFVar (!lctx.contains ·)
    if out (← instantiateMVars xd.type) || xd.value?.any out then return
    lctx := lctx.addDecl xd
  let outOfScope (e : Expr) := e.hasAnyFVar fun fv => !lctx.contains fv
  let mut changed := false
  for mv in ← getMVars (← instantiateMVarsS b) do
    let d ← mv.getDecl
    unless d.kind matches .natural do continue
    unless d.lctx.numIndices > decl.lctx.numIndices do continue
    if outOfScope (← instantiateMVars d.type) then continue
    modifyMCtx (·.modifyExprMVarDecl mv fun d =>
      { d with lctx, localInstances := decl.localInstances })
    changed := true
  if changed then
    (modify fun s => { s with maxFVar := {} } : Sym.SymM Unit)

/-! ### Postponed holes

A hole `?F k` at a closed key `k` of a type with more than one value waits for all its keys.
Presume that the run reaches `?F 1`, `?F 2` and `?F 3`. The goal of `?F 2` decides the test `2 = 1`
with the simp set of the run and `reduceCtorEq`, and continues at a fresh cell `?G₂` of the context
of `?F` through a proof hole `?e₂ : ?F 2 = ?G₂`. A goal at a recorded key continues at the cell of
that key. After the run, `closePostponedHoles` assigns
`?F := fun x => if x = 1 then ?G₁ else if x = 2 then ?G₂ else ?G₃` and proves each `?eᵢ` from the
decided tests. A single key gives `?F := fun _ => ?G₁`. A goal that reaches `?F` at distinct free
variables `xs` fills `?F` by the delayed assignment `?F xs := ?b`, and `closePostponedHoles` checks
`?b[xs := kᵢ] ≡ ?Gᵢ` for each visit of a key `kᵢ`. -/

structure PostponedKey where
  key : Array Expr
  cell : Expr
  deriving Inhabited

structure PostponedVisit where
  args : Array Expr
  idx : Nat
  proof : MVarId
  negs : Array Expr
  pos : Expr
  prog : Expr
  specs : SpecTheorems
  deriving Inhabited

structure PostponedHole where
  doms : Array (Name × Expr)
  β : Expr
  tested : Array Nat
  keys : Array PostponedKey := #[]
  visits : Array PostponedVisit := #[]
  deriving Inhabited

initialize postponedHolesExt : SymExtension (Std.HashMap MVarId PostponedHole) ←
  registerSymExtension (pure {})

-- The postponed holes that a goal reaches at distinct free variables, with their keys and visits.
initialize openedHolesExt : SymExtension (Array (MVarId × PostponedHole)) ←
  registerSymExtension (pure #[])

def postponedHole? (hole : MVarId) (xs : Array Expr) : VCGenM (Option PostponedHole) := do
  unless (← hole.getKind) matches .natural do return none
  if ← hole.isDelayedAssigned then return none
  let mut tested := #[]
  for i in [0:xs.size] do
    unless (← classifyHoleArg xs[i]!) matches some .drop do tested := tested.push i
  if tested.isEmpty then return none
  let mut ty ← instantiateMVars (← hole.getType)
  let mut doms := #[]
  for _ in [0:xs.size] do
    let .forallE nm d body _ := ty | return none
    doms := doms.push (nm, d)
    ty := body
  if ty.hasLooseBVars || doms.any (·.2.hasLooseBVars) then return none
  return some { doms := ← doms.mapM fun (nm, d) => return (nm, ← shareCommon d),
                β := ← shareCommon ty, tested }

-- The test `args = key` on the tested positions, and its proof by reflexivity for `args := key`.
def keyTest (r : PostponedHole) (args key : Array Expr) : SymM (Expr × Expr) := do
  let mut acc : Option (Expr × Expr) := none
  for i in r.tested.reverse do
    let κ := r.doms[i]!.2
    let v ← Sym.getLevel κ
    let eq ← mkAppNS (← mkConstS ``Eq [v]) #[κ, args[i]!, key[i]!]
    let refl := mkApp2 (mkConst ``Eq.refl [v]) κ key[i]!
    acc := some <| ← match acc with
      | none => pure (eq, refl)
      | some (c, h) => do
        pure (← mkAppNS (← mkConstS ``And) #[eq, c], mkApp4 (mkConst ``And.intro) eq c refl h)
  let some res := acc | throwError "distill: a postponed hole without a tested argument"
  return res

-- `some (true, h : args = key)`, `some (false, h : ¬ args = key)`, or `none` if the simp set of the
-- run leaves the test open.
def decideKeyTest (r : PostponedHole) (args key : Array Expr) :
    VCGenM (Option (Bool × Expr) × Expr) := do
  let (c, refl) ← keyTest r args key
  if r.tested.all fun i => args[i]! == key[i]! then return (some (true, refl), c)
  let some methods := (← read).simpMethods | return (none, c)
  let methods := { methods with post := methods.post >> Grind.NormSym.reduceCtorEq }
  -- The run shares the persistent simp state of `runSimp`.
  let st ← modifyGet fun s => (s.simpState, { s with simpState := {} })
  let (r, st) ← Sym.Simp.SimpM.run (Sym.Simp.simp c) methods (← read).simpConfig st
  modify fun s => { s with simpState := st }
  let .step c' h .. := r | return (none, c)
  if c'.isConstOf ``True then return (some (true, mkApp2 (mkConst ``of_eq_true) c h), c)
  if c'.isConstOf ``False then return (some (false, mkApp2 (mkConst ``of_eq_false) c h), c)
  return (none, c')

def wpPostponedHole? (specs : SpecTheorems) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option MVarId) := do
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let .mvar hole := abs.getAppFn | return none
  let xs := abs.getAppArgs
  if xs.isEmpty then return none
  let r? := (← postponedHolesExt.getState)[hole]?
  unless xs.all (fun x => !x.hasFVar && !x.hasMVar) do
    let some r := r? | return none
    unless xs.all (·.isFVar) && (xs.toList.map (·.fvarId!)).eraseDups.length == xs.size do
      throwError "distill: the run postpones a hole at closed keys, and a goal reaches the hole at \
        the open arguments {xs}"
    -- The goal at the free variables `xs` fills the hole by delayed assignment (`fillAbstractHole`).
    postponedHolesExt.modifyState (·.erase hole)
    openedHolesExt.modifyState (·.push (hole, r))
    trace[Elab.Tactic.Do.vcgen] "postponed hole {mkMVar hole} at the free variables {xs}"
    return none
  let some r ← (match r? with | some r => pure (some r) | none => postponedHole? hole xs)
    | return none
  let mut negs := #[]
  let mut found := none
  for j in [0:r.keys.size] do
    match ← decideKeyTest r xs r.keys[j]!.key with
    | (some (true, pos), _) => found := some (j, pos); break
    | (some (false, neg), _) => negs := negs.push neg
    | (none, c) =>
      throwError "distill: the simp set of the run does not decide whether the key {xs} of a \
        postponed hole is the key {r.keys[j]!.key}:{indentExpr c}"
  let (j, pos, r) ← match found with
    | some (j, pos) => pure (j, pos, r)
    | none => do
      let decl ← hole.getDecl
      let G ← shareCommon (← mkFreshExprMVarAt decl.lctx decl.localInstances r.β)
      pure (r.keys.size, (← keyTest r xs xs).2, { r with keys := r.keys.push { key := xs, cell := G } })
  let G := r.keys[j]!.cell
  let e ← mkFreshExprSyntheticOpaqueMVar
    (← shareCommon (← mkAppNS (← mkConstS ``Eq [← Sym.getLevel r.β]) #[r.β, abs, G]))
  let visit : PostponedVisit :=
    { args := xs, idx := j, proof := e.mvarId!, negs, pos, prog := info.prog, specs }
  postponedHolesExt.modifyState (·.insert hole { r with visits := r.visits.push visit })
  trace[Elab.Tactic.Do.vcgen] "postponed hole {mkMVar hole} at the key {xs}: cell {j}"
  let info := { info with args := info.args.set! (WRPApp.progIdx + 1) abs }
  return some (← rewriteProg goal info G e (WRPApp.progIdx + 1))

-- The value of the hole `?F` at the arguments `args`, for a hole that a goal fills by the delayed
-- assignment `?F xs := ?b`.
def openedHoleAt (hole : MVarId) (args : Array Expr) : SymM Expr := do
  let some d ← getDelayedMVarAssignment? hole
    | instantiateMVarsS (← mkAppNS (← shareCommon (mkMVar hole)) args)
  let b ← instantiateMVarsS (mkMVar d.mvarIdPending)
  instantiateRevS (← shareCommon (b.abstract d.fvars)) args

def closePostponedHoles : SymM Unit := do
  for (hole, r) in (← openedHolesExt.getState) do
    let u ← Sym.getLevel r.β
    for v in r.visits do
      let G ← instantiateMVarsS r.keys[v.idx]!.cell
      let inst ← openedHoleAt hole v.args
      if inst.getAppFn.isMVar && inst.getAppFn.mvarId! == hole then
        throwError "distill: no goal at free variables fills the postponed hole of the program at \
          the key {v.args}:{indentExpr v.prog}"
      unless ← isDefEqS inst G do
        let thms ← SpecTheorems.findSpecs v.specs v.prog
        let cands := if thms.isEmpty then m!"" else m!" Candidates were {thms.map (·.proof)}."
        throwError "No spec applicable to the program at the key {v.args} of a postponed hole: the \
          abstract program does not match.{cands}\n\
          The program:{indentExpr v.prog}\n\
          The abstract program of the hole at the key:{indentExpr inst}\n\
          The abstract program that the goal at the key synthesizes:{indentExpr G}"
      v.proof.assign (mkApp2 (mkConst ``Eq.refl [u]) r.β G)
  openedHolesExt.modifyState fun _ => #[]
  for (hole, r) in (← postponedHolesExt.getState) do
    if (← hole.isAssigned) || (← hole.isDelayedAssigned) then
      let v := r.visits[0]!
      throwError "distill: a step of the run assigns the postponed hole of the program at the key \
        {v.args}:{indentExpr v.prog}"
    let n := r.keys.size
    let m := r.doms.size
    let u ← Sym.getLevel r.β
    -- The chain `if args = k₀ then G₀ else … else Gₙ₋₁` and its suffixes, with their tests.
    let chain (args : Array Expr) : SymM (Array (Expr × Expr × Expr)) := do
      let mut acc := r.keys[n - 1]!.cell
      let mut out := #[(acc, acc, acc)]
      for j' in [0:n - 1] do
        let j := n - 2 - j'
        let (c, _) ← keyTest r args r.keys[j]!.key
        let inst ← mkAppNS (← mkConstS ``Classical.propDecidable) #[c]
        acc ← mkAppNS (← mkConstS ``ite [u]) #[r.β, c, inst, r.keys[j]!.cell, acc]
        out := out.push (acc, c, inst)
      return out.reverse
    let bvars ← (List.range m).toArray.mapM fun i => mkBVarS (m - 1 - i)
    let body := (← chain bvars)[0]!.1
    hole.assign (← shareCommon (r.doms.foldr (fun (nm, d) acc => .lam nm d acc .default) body))
    for v in r.visits do
      let S ← chain v.args
      let i := v.idx
      let G := r.keys[i]!.cell
      let mut p := if i + 1 == n then mkApp2 (mkConst ``Eq.refl [u]) r.β G
        else mkAppN (mkConst ``ite_eq_left [u]) #[S[i]!.2.1, S[i]!.2.2, v.pos, r.β, G, S[i + 1]!.1]
      for j' in [0:i] do
        let j := i - 1 - j'
        let (_, c, inst) := S[j]!
        let hj := mkAppN (mkConst ``ite_eq_right [u]) #[c, inst, v.negs[j]!, r.β, r.keys[j]!.cell, S[j + 1]!.1]
        p := mkAppN (mkConst ``Eq.trans [u]) #[r.β, S[j]!.1, S[j + 1]!.1, G, hj, p]
      v.proof.assign p
  postponedHolesExt.modifyState fun _ => {}

/-- A fresh hole of type `β` in the current context. If `β` is a pair type `β₁ × β₂`, the
hole is the pair of fresh holes for the components, so that a `match` on the witness reduces. -/
partial def mkWitnessHole (β : Expr) : VCGenM Expr := do
  let env ← getEnv
  let .const S us := β.getAppFn | return ← shareCommon (← mkFreshExprMVar β)
  unless S == ``Prod do return ← shareCommon (← mkFreshExprMVar β)
  let some info := getStructureInfo? env S | return ← shareCommon (← mkFreshExprMVar β)
  let ctor := getStructureCtor env S
  let params := β.getAppArgs
  unless params.size == ctor.numParams do return ← shareCommon (← mkFreshExprMVar β)
  let mut ty := ctor.type.instantiateLevelParams ctor.levelParams us
  for p in params do
    let .forallE _ _ body _ := ty | return ← shareCommon (← mkFreshExprMVar β)
    ty := body.instantiate1 p
  let mut fields := #[]
  for _ in [0:info.fieldNames.size] do
    let .forallE _ d body _ := ty | return ← shareCommon (← mkFreshExprMVar β)
    let f ← mkWitnessHole (← shareCommon d)
    fields := fields.push f
    ty := body.instantiate1 f
  mkAppNS (← mkConstS ctor.name us) (params ++ fields)

/-- Strategy 9b: introduce an existential on the `Prop` lattice. The witness of `pre ⊑ ∃ x, p x` is a
fresh hole `?x` in the goal's context (`mkWitnessHole`), and the goal continues as `pre ⊑ p ?x`. The
witness of type `Whole T` is one hole of type `T`. -/
def rhsExistsIntro? (goal : MVarId) (α pre rhs : Expr) : VCGenM (Option MVarId) := do
  unless α.isProp do return none
  let_expr Exists β p := rhs | return none
  let x ← if β.isAppOfArity ``Whole 1 then shareCommon (← mkFreshExprMVar β.appArg!)
    else mkWitnessHole β
  let px ← betaS p #[x]
  let target ← goal.getType
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppNS target.getAppFn (target.getAppArgs.set! 3 px))
  goal.assign (mkApp5 (mkConst ``le_exists_of_le [← Sym.getLevel β]) β pre p x g)
  return some g.mvarId!

/-- The test whether a term mentions a free variable outside the context of the abstract hole of
`info`, or `none` if the abstract program is not a hole. The context of the hole `?h xs` holds the
variables that `patternHole?` reads off `xs`: for `?h (a, b)`, the variables `a` and `b`. -/
def outsideHole? (info : WRPApp) : VCGenM (Option (Expr → Bool)) := do
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let .mvar hole := abs.getAppFn | return none
  let decl ← hole.getDecl
  let mut ys := #[]
  for x in abs.getAppArgs do
    match ← classifyHoleArg x with
    | some (.keep y) => ys := ys.push y
    | some (.fields ps) => ys := ys ++ ps.map (·.2)
    | _ => pure ()
  return some fun e => e.hasAnyFVar fun fv => !decl.lctx.contains fv && !ys.contains (.fvar fv)

/-- Distill a `let` or `have` of a pure value into a `let` or `have` of the abstract
value. For `have x := e; b` and an abstract hole, the hole becomes `have x' := ?e'; ?k x'`, the value
solver closes `PureRefinement x ?e' True ?R` for the local definition `x := e`, and the run
continues on `b` and `?k x'` with the entry `PureRefinement x x' True R`. The guards of the solution
are verification conditions. A value that no rule abstracts is an error. -/
def wpHaveAbs? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (List MVarId)) := do
  let .letE name type val body nondep := info.prog | return none
  if isDuplicable (← getEnv) (← reduceHead val) || Lean.Elab.Tactic.Do.isJP name then return none
  let abs ← instantiateMVarsIfMVarAppS info.abs
  unless abs.getAppFn.isMVar do return none
  goal.withContext do
    let .sort (.succ u) ← instantiateMVarsS (← Sym.inferType type) | return none
    let (g, filled) ← fillAbstractHole goal info
    -- A hole that stays unfilled after the generalization of its arguments: the run continues on
    -- the generalized goal.
    let some (_, _, b) := filled | return if g == goal then none else some [g]
    let goal := g
    let v ← mkFreshLevelMVar
    let α' ← shareCommon (← mkFreshExprMVar (← mkSortS (.succ v)))
    let e' ← shareCommon (← mkFreshExprMVar α')
    let k ← shareCommon (← mkFreshExprMVar (← mkForallS name .default α' (← Sym.inferType b)))
    b.mvarId!.assign (← mkLetS name α' e' (← mkAppS k (← mkBVarS 0)) nondep)
    restoreHoleScope filled
    let R ← shareCommon (← mkFreshExprMVar
      (← mkForallS `c .default type (← mkForallS `a .default α' (← mkSortS .zero))))
    let wp ← mkAppNS info.head ((info.args.set! WRPApp.progIdx body).set! (WRPApp.progIdx + 1) b)
    let (x, goal) ← introLet goal name type val (← mkAppNS wp info.excessArgs) nondep
    goal.withContext do
    let xE ← mkFVarS x
    let PR ← mkConstS ``Distillery.PureRefinement [u, v]
    let tru ← mkConstS ``True
    let hpr ← mkFreshExprSyntheticOpaqueMVar
      (← shareCommon (← mkAppNS PR #[type, α', xE, e', tru, R]))
    let target ← goal.getType
    let relArgs := target.getAppArgs
    let rhs := relArgs.back!
    let contTy ← withLocalDeclD name α' fun x' => do
      let x' ← mkFVarS x'.fvarId!
      withLocalDeclD `hx (← mkAppNS PR #[type, α', xE, x', tru, R]) fun hx => do
        let hx ← mkFVarS hx.fvarId!
        let rhs' ← mkAppNS rhs.getAppFn (rhs.getAppArgs.set! (WRPApp.progIdx + 1) (← betaS k #[x']))
        let rel ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) rhs')
        mkForallFVarsS #[x', hx] rel
    let cont ← mkFreshExprSyntheticOpaqueMVar (← shareCommon contTy) (← goal.getTag)
    goal.assign (mkApp2 cont e' hpr)
    let vcs ← solvePureRefinement scope scope.pureEnv hpr.mvarId!
    let .goal _ g ← Sym.introN cont.mvarId! 2
      | throwError "distill: failed to introduce the abstract value of the `have` {name}"
    trace[Elab.Tactic.Do.vcgen] "have-abstract: {name} ↦ {← instantiateMVarsS e'}"
    return some (g :: vcs)

/-- An abstract join point: the join point `jp` of the concrete program, the abstract join point
`jp'`, and for each join parameter the abstract type and the relation of its entry, or `none` for a
`PUnit` parameter, which `jp'` takes as it is. -/
structure AbsJoinPoint where
  jp : JoinPoint
  abs : Expr
  params : Array (Option (Expr × Expr))
  deriving Inhabited

/-- The abstract join points of the run, keyed by the variable of the concrete join point. -/
initialize absJoinPointsExt : SymExtension (Std.HashMap FVarId AbsJoinPoint) ←
  registerSymExtension (pure {})

/-- The `PureRefinement` goal `PureRefinement c c' True R` at the universes of `T` and `τ`. -/
def mkEntryType (T τ c c' R : Expr) : VCGenM Expr := do
  let u := (← Sym.getLevel T).dec.getD .zero
  let v := (← Sym.getLevel τ).dec.getD .zero
  mkAppNS (← mkConstS ``Distillery.PureRefinement [u, v]) #[T, τ, c, c', ← mkConstS ``True, R]

/-- The rule of consequence for the postcondition: `pre ⊑ wrp γ x a post' E ss` from
`post ⊑ post'` and `pre ⊑ wrp γ x a post E ss`, over the program `x`, the abstract program `a`, the
states `ss`, both postconditions, the exception postcondition and the precondition. -/
def mkBackwardRuleForConsequence (info : WRPApp) : MetaM BackwardRule := do
  let info ← info.schematicConcretization
  let postTy ← mkArrow info.Value (← mkArrow info.AValue info.Pred)
  let prf ← withLocalDeclD `x info.Prog fun x => withLocalDeclD `a info.args[1]! fun a => do
    let ssTys ← info.excessArgs.mapM fun s => return (`s, ← Meta.inferType s)
    withLocalDeclsDND ssTys fun ss => do
    withLocalDeclD `post postTy fun post => withLocalDeclD `post' postTy fun post' => do
    withLocalDeclD `E info.EPosts fun eposts => do
    let wrpOf (q : Expr) :=
      mkAppN info.head ((((info.args.set! WRPApp.progIdx x).set! (WRPApp.progIdx + 1) a).set! 20 q).set! 21 eposts)
    let W := wrpOf post
    let B ← Meta.inferType (mkAppN (wrpOf post') ss)
    withLocalDeclD `pre B fun pre => do
    withLocalDeclD `h (← mkAppM ``PartialOrder.rel #[post, post']) fun h => do
    withLocalDeclD `h' (← mkAppM ``PartialOrder.rel #[pre, mkAppN W ss]) fun h' => do
    let refl ← mkAppOptM ``PartialOrder.rel_refl #[none, none, some W]
    let M := mkAppN (mkConst ``Distillery.wrp_mono_post_le info.head.constLevels!) <|
      (info.args.take 18).push a ++ #[x, post, post', eposts, h, W, refl]
    let prf ← mkAppM ``PartialOrder.rel_trans #[h', mkAppN M ss]
    mkLambdaFVars (#[x, a] ++ ss ++ #[post, post', eposts, pre, h, h']) prf
  let res ← abstractMVars (← instantiateMVars prf)
  mkBackwardRuleFromExpr res.expr res.paramNames.toList

/-- The rules of consequence of the run, keyed by `(instWP, excessArgs.size)`. -/
initialize consequenceRuleCacheExt : SymExtension (Std.HashMap (ExprPtr × Nat) BackwardRule) ←
  registerSymExtension (pure {})

def mkBackwardRuleForConsequenceCached (info : WRPApp) : VCGenM BackwardRule := do
  let key := (ExprPtr.mk info.instWP, info.excessArgs.size)
  if let some rule := (← consequenceRuleCacheExt.getState)[key]? then return rule
  let rule ← (← withNewMCtxDepth <| liftMetaM <| mkBackwardRuleForConsequence info).shareCommon
  consequenceRuleCacheExt.modifyState (·.insert key rule)
  return rule

/-- The postconditions that `wpWeakenPost?` weakened: the hypothesis `?H` of each, with its join
point. -/
initialize postJoinPointsExt : SymExtension (Std.HashMap MVarId JoinPoint) ←
  registerSymExtension (pure {})

/-- Weaken the postcondition `Q` of a split that `Q` would copy into each branch. `Q` contains a
`wrp`, such as the continuation `fun cv av => wrp γ (k cv) (?a₂ av) Q' E` of a bind whose first
action splits. The rule of consequence gives the split the postcondition
`fun cv av ss => PureRefinement cv av True ?R ∧ ?H cv av ss` and the goal
`(fun cv av ss => PureRefinement cv av True ?R ∧ ?H cv av ss) ⊑ Q`. Each leaf of the split that
reaches `?H` is a jump (`wpPostJump?`), and `finalizeJoinPoint` assigns `?H` as for `vcgen +jp`,
before the run reaches the goal for `Q`. So the run proves `Q` once, at variables `cv` and `av`. A
split that jumps to an abstract join point keeps `Q`. -/
def wpWeakenPost? (goal : MVarId) (info : WRPApp) : VCGenM (Option (List MVarId)) :=
    goal.withContext do
  let some _ ← liftMetaM <| Lean.Elab.Tactic.Do.getSplitInfo? info.prog | return none
  let Q ← instantiateMVarsS info.args[20]!
  unless (Q.find? (·.isConstOf ``Distillery.wrp)).isSome do return none
  -- A jump to a join point shares the continuation already, and the spec of the join point states
  -- the postcondition `Q`.
  let jps ← absJoinPointsExt.getState
  if info.prog.hasAnyFVar jps.contains then return none
  let some last := (← getLCtx).lastDecl | return none
  let n := info.excessArgs.size
  let isPropBase ← forallBoundedTelescope info.Pred n fun _ B => return B.isProp
  unless isPropBase do return none
  -- The premise `pre ⊑ wrp γ x a ?post E ss` of the rule is the goal of the split, and its
  -- precondition `pre` is the one of `goal`.
  let_expr PartialOrder.rel _ _ pre _ := (← goal.getType) | return none
  if (← instantiateMVarsS pre).isMVar then return none
  let rule ← mkBackwardRuleForConsequenceCached info
  let .goals gs ← rule.apply goal | return none
  -- The goal of the split and the goal `post ⊑ Q`, whose `post` is the weakened postcondition.
  let mut split? := none
  let mut cons? := none
  for g in gs do
    let ty ← instantiateMVarsS (← g.getType)
    if let some (_, _, lhs, _) := ty.app4? ``PartialOrder.rel then
      match lhs with
      | .mvar m => if ← m.isAssigned then split? := some g else cons? := some (g, m)
      | _ => split? := some g
  let (some split, some (cons, post)) := (split?, cons?)
    | throwError "distill: the rule of consequence for {info.prog} has no goal of the split or \
        no goal of the postcondition"
  let lctx ← getLCtx
  let localInsts ← getLocalInstances
  let V := info.Value
  let AV := info.AValue
  let R ← shareCommon (← mkFreshExprMVar
    (← mkForallS `c .default V (← mkForallS `a .default AV (← mkSortS .zero))))
  let (hyp, postVal) ← withLocalDeclD `cv V fun cv => withLocalDeclD `av AV fun av => do
    let cv ← mkFVarS cv.fvarId!
    let av ← mkFVarS av.fvarId!
    forallBoundedTelescope info.Pred n fun ss _ => do
    let ss ← ss.mapM (mkFVarS ·.fvarId!)
    let hyp ← shareCommon (← mkFreshExprMVarAt lctx localInsts
      (← Lean.Meta.withLocalDeclD `cv V fun cv' => Lean.Meta.withLocalDeclD `av AV fun av' => do
        forallBoundedTelescope info.Pred n fun ss' _ => do
        let xs ← (#[cv', av'] ++ ss').mapM (mkFVarS ·.fvarId!)
        mkForallFVarsS xs (← mkSortS .zero)) .syntheticOpaque)
    let entry ← mkEntryType V AV cv av R
    let body ← mkAppNS (← mkConstS ``And) #[entry, ← mkAppNS hyp (#[cv, av] ++ ss)]
    return (hyp, ← mkLambdaFVarsS (#[cv, av] ++ ss) body)
  post.assign postVal
  let jp : JoinPoint :=
    { spec := ← mkFVarS last.fvarId, top := ← mkConstS ``True, hyp := hyp.mvarId!,
      rhsGoal := cons, numStates := n }
  modify fun s => { s with pendingJoinPoints := s.pendingJoinPoints.insert cons (jp, #[]) }
  postJoinPointsExt.modifyState (·.insert hyp.mvarId! jp)
  trace[Elab.Tactic.Do.vcgen] "weaken the postcondition of {info.prog}"
  return some [split, cons]

/-- Close a goal `pre ⊑ ?H cv av ss` of a leaf that reaches the weakened postcondition `?H` of
`wpWeakenPost?` by the proof `?pf : ?H cv av ss`, which `finalizeJoinPoint` assigns, and record the
leaf as a jump. -/
def wpPostJump? (scope : Scope) (goal : MVarId) (rhs : Expr) : VCGenM (Option (List MVarId)) := do
  let rhs ← instantiateMVarsS rhs
  let .mvar h := rhs.getAppFn | return none
  let some jp := (← postJoinPointsExt.getState)[h]? | return none
  let_expr PartialOrder.rel _ _ pre _ := (← goal.getType) | return none
  let args := rhs.getAppArgs
  let pf ← shareCommon (← mkFreshExprSyntheticOpaqueMVar rhs)
  goal.assign (mkApp3 (mkConst ``le_of_holds) pre rhs pf)
  modify fun s => { s with
    pendingJoinPoints := s.pendingJoinPoints.modify jp.rhsGoal fun (jp, jumps) =>
      (jp, jumps.push { proof := pf.mvarId!, args, scope }) }
  trace[Elab.Tactic.Do.vcgen] "postcondition jump: {rhs}"
  return some []

/-- The number of parameters of a join point of type `joinTy` that returns a program of type `resTy`,
or `none` if `joinTy` is not syntactically a function type into `resTy`. -/
def getNumJoinParams (joinTy resTy : Expr) : Option Nat :=
  if joinTy == resTy then
    some 0
  else match joinTy with
    | .mdata _ joinTy => getNumJoinParams joinTy resTy
    | .forallE _ _ joinTy _ => (· + 1) <$> getNumJoinParams joinTy resTy
    | _ => none

/-- Distill the join point `have jp := fun xs => k xs; body` of the do-elaborator into an abstract
join point. The abstract hole becomes `have jp' := ?k'; ?B jp'`. The goal for `body` receives `jp'`
and the spec `∀ xs ss x₁' h₁ … xₙ' hₙ, ?H xs ss → ⊤ ⊑ wrp γ (jp xs) (jp' xs') Q E ss`, where
`hᵢ : PureRefinement xᵢ xᵢ' True Rᵢ` is the entry of the join parameter `xᵢ`. The goal for the join
RHS is `∀ xs ss x₁' h₁ … xₙ' hₙ, ?H xs ss → ⊤ ⊑ wrp γ (k xs) (?k' xs') Q E ss`. `wpAbsJump?` closes each jump with
the spec, and `finalizeJoinPoint` assigns `?H` before the run reaches the join RHS, as in
`vcgen +jp`. The join RHS is distilled once, into `?k'`. -/
def wpJoinPoint? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (Scope × List MVarId)) := do
  let .letE name type val body nondep := info.prog | return none
  unless Lean.Elab.Tactic.Do.isJP name do return none
  let abs ← instantiateMVarsIfMVarAppS info.abs
  unless abs.getAppFn.isMVar do return none
  goal.withContext do
    let_expr PartialOrder.rel α inst _ _ := (← goal.getType) | return none
    let some top ← forallBoundedTelescope info.Pred info.excessArgs.size fun ss B' => do
        let ss ← ss.mapM (mkFVarS ·.fvarId!)
        let some instB ← latticeOfOrder? inst | return none
        let some u := (← Sym.getLevel B').dec | return none
        let top ← mkAppNS (← mkConstS ``Lean.Order.top [u]) #[← shareCommon B', instB]
        if top.hasAnyFVar (ss.map (·.fvarId!)).contains then return none
        return some top
      | return none
    let some numParams := getNumJoinParams type info.Prog | return none
    -- The join parameters, with a fresh abstract type and relation for each one but a `PUnit`.
    let some paramTys ← forallBoundedTelescope type numParams fun xs _ => do
        let tys ← xs.mapM fun x => do instantiateMVars (← Sym.inferType x)
        if tys.any (·.hasAnyFVar (xs.map (·.fvarId!)).contains) then return none
        return some (← tys.mapM (shareCommon ·))
      | return none
    let params ← paramTys.mapM fun T => do
      if T.isAppOf ``PUnit then return none
      let v ← mkFreshLevelMVar
      let τ ← shareCommon (← mkFreshExprMVar (← mkSortS (.succ v)))
      let R ← shareCommon (← mkFreshExprMVar
        (← mkForallS `c .default T (← mkForallS `a .default τ (← mkSortS .zero))))
      return some (τ, R)
    let (g, filled) ← fillAbstractHole goal info
    -- A hole that stays unfilled after the generalization of its arguments: the run continues on
    -- the generalized goal.
    let some (_, _, b) := filled | return if g == goal then none else some (scope, [g])
    let goal := g
    let AProg ← Sym.inferType b
    let absTys := (paramTys.zip params).map fun (T, p) => p.map (·.1) |>.getD T
    let jpTy' ← absTys.foldrM (fun τ acc => mkForallS `x .default τ acc) AProg
    let k ← shareCommon (← mkFreshExprMVar jpTy')
    let B ← shareCommon (← mkFreshExprMVar (← mkForallS name .default jpTy' AProg))
    b.mvarId!.assign (← mkLetS name jpTy' k (← mkAppS B (← mkBVarS 0)) nondep)
    restoreHoleScope filled
    let wp ← mkAppNS info.head ((info.args.set! WRPApp.progIdx body).set! (WRPApp.progIdx + 1) b)
    let (jp, goal) ← introLet goal name type val (← mkAppNS wp info.excessArgs) nondep
    goal.withContext do
    let goalTy ← goal.getType
    let rhs := goalTy.appArg!
    let jpFVar ← mkFVarS jp
    let lctx ← getLCtx
    let localInsts ← getLocalInstances
    -- `⊤`, the hypothesis `?H`, and the entailments over the join parameters `xs`, the states `ss`
    -- and the binders `x₁' h₁ … xₙ' hₙ` of the abstract parameters with a relation.
    let hyp ← forallBoundedTelescope type numParams fun xs _ => do
        forallBoundedTelescope info.Pred info.excessArgs.size fun ss _ => do
      let xs ← xs.mapM (mkFVarS ·.fvarId!)
      let ss ← ss.mapM (mkFVarS ·.fvarId!)
      shareCommon (← mkFreshExprMVarAt lctx localInsts
        (← mkForallFVarsS (xs ++ ss) (← mkSortS .zero)) .syntheticOpaque)
    let entails (progOf : Array Expr → VCGenM Expr) (absOf : Array Expr → VCGenM Expr) :
        VCGenM Expr :=
      forallBoundedTelescope type numParams fun xs _ => do
      forallBoundedTelescope info.Pred info.excessArgs.size fun ss _ => do
      let xs ← xs.mapM (mkFVarS ·.fvarId!)
      let ss ← ss.mapM (mkFVarS ·.fvarId!)
      let rec tele (i : Nat) (xs' bs : Array Expr) : VCGenM Expr := do
        if h : i < xs.size then
          match params[i]! with
          | none => tele (i + 1) (xs'.push xs[i]) bs
          | some (τ, R) =>
            withLocalDeclD `x τ fun x' => do
            let x' ← mkFVarS x'.fvarId!
            withLocalDeclD `h (← mkEntryType paramTys[i]! τ xs[i] x' R) fun hx => do
            tele (i + 1) (xs'.push x') (bs.push x' |>.push (← mkFVarS hx.fvarId!))
        else
          let wp ← mkAppNS (← mkAppNS info.head
            ((info.args.set! WRPApp.progIdx (← progOf xs)).set! (WRPApp.progIdx + 1) (← absOf xs'))) ss
          let rel ← mkAppNS (← mkConstS ``PartialOrder.rel goalTy.getAppFn.constLevels!)
            #[α, inst, top, wp]
          mkForallFVarsS (xs ++ ss ++ bs) (← mkForallS `h .default (← mkAppNS hyp (xs ++ ss)) rel)
      tele 0 #[] #[]
    let rhsTy ← entails (betaS val ·) (mkAppNS k ·)
    let mkSpecTy (J : Expr) : VCGenM Expr := entails (mkAppNS jpFVar ·) (mkAppNS J ·)
    let rhsGoal ← mkFreshExprSyntheticOpaqueMVar (← shareCommon rhsTy) (← goal.getTag)
    let bodyTy ← withLocalDeclD name jpTy' fun J => do
      let J ← mkFVarS J.fvarId!
      let specTy ← mkSpecTy J
      withLocalDeclD `__do_jp_spec specTy fun S => do
        let S ← mkFVarS S.fvarId!
        let rhs' ← mkAppNS rhs.getAppFn (rhs.getAppArgs.set! (WRPApp.progIdx + 1) (← mkAppS B J))
        let rel ← mkAppNS goalTy.getAppFn (goalTy.getAppArgs.set! 3 rhs')
        mkForallFVarsS #[J, S] rel
    let bodyGoal ← mkFreshExprSyntheticOpaqueMVar (← shareCommon bodyTy) (← goal.getTag)
    goal.assign (mkApp2 bodyGoal k rhsGoal)
    let .goal decls g ← Sym.introN bodyGoal.mvarId! 2
      | throwError "distill: failed to introduce the abstract join point {name}"
    let joinPoint : JoinPoint :=
      { spec := ← mkFVarS decls[1]!, top, hyp := hyp.mvarId!, rhsGoal := rhsGoal.mvarId!,
        numStates := info.excessArgs.size }
    modify fun s => { s with
      pendingJoinPoints := s.pendingJoinPoints.insert joinPoint.rhsGoal (joinPoint, #[]) }
    absJoinPointsExt.modifyState (·.insert jp { jp := joinPoint, abs := ← mkFVarS decls[0]!, params })
    trace[Elab.Tactic.Do.vcgen] "abstract join point: {name}"
    return some (scope, [g, rhsGoal.mvarId!])

/-- Close the goal `⊤ ⊑ wrp γ (jp vs) A Q E ss` of a jump to an abstract join point with the spec
`spec vs ss v₁' h₁ … vₙ' hₙ ?pf`. The value solver abstracts each argument `vᵢ` to `vᵢ'`, and the abstract
program `A` becomes `jp' vs'`. `finalizeJoinPoint` assigns `?pf : ?H vs ss`. -/
def wpAbsJump? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (List MVarId)) := do
  let some fv := info.prog.getAppFn.fvarId? | return none
  let some ajp := (← absJoinPointsExt.getState)[fv]? | return none
  let jp := ajp.jp
  goal.withContext do
  let_expr PartialOrder.rel _ _ pre _ := (← goal.getType) | return none
  unless pre == jp.top && info.excessArgs.size == jp.numStates do return none
  let args := info.prog.getAppArgs
  unless args.size == ajp.params.size do return none
  goal.withContext do
    let (g, filled) ← fillAbstractHole goal info
    -- A hole that stays unfilled after the generalization of its arguments: the run continues on
    -- the generalized goal.
    let some (_, _, b) := filled | return if g == goal then none else some [g]
    let goal := g
    let mut absArgs := #[]
    let mut bs := #[]
    let mut vcs := #[]
    for a in args, p in ajp.params do
      let some (τ, R) := p |
        -- A parameter of type `PUnit`.
        let u := (← Sym.inferType a).getAppFn.constLevels!
        absArgs := absArgs.push (← mkConstS ``PUnit.unit u)
        continue
      let a' ← shareCommon (← mkFreshExprMVar τ)
      let T ← Sym.inferType a
      let h ← mkFreshExprSyntheticOpaqueMVar (← shareCommon (← mkEntryType T τ a a' R))
      vcs := vcs ++ (← solvePureRefinement scope scope.pureEnv h.mvarId!)
      let a' ← instantiateMVarsS a'
      absArgs := absArgs.push a'
      bs := bs.push a' |>.push h
    b.mvarId!.assign (← mkAppNS ajp.abs absArgs)
    let pf ← shareCommon (← mkFreshExprSyntheticOpaqueMVar
      (← mkAppNS (← mkMVarS jp.hyp) (args ++ info.excessArgs)))
    goal.assign (mkAppN jp.spec (args ++ info.excessArgs ++ bs |>.push pf))
    modify fun s => { s with
      pendingJoinPoints := s.pendingJoinPoints.modify jp.rhsGoal fun (jp, jumps) =>
        (jp, jumps.push { proof := pf.mvarId!, args := args ++ info.excessArgs, scope }) }
    trace[Elab.Tactic.Do.vcgen] "abstract jump: {info.prog} ↦ {← instantiateMVarsS b}"
    return some vcs.toList

/-- The `MatchChain`s of the matchers that the run has seen. -/
initialize matchChainExt : SymExtension (Std.HashMap Name (Option MatchChain)) ←
  registerSymExtension (pure {})

/-- Cached version of `mkMatchChain`. Cache key: the matcher name. -/
def mkMatchChainCached (matcherName : Name) : VCGenM (Option MatchChain) := do
  if let some chain := (← matchChainExt.getState)[matcherName]? then return chain
  let chain ← liftMetaM <| withNewMCtxDepth <| mkMatchChain matcherName
  let chain ← chain.mapM fun c => return { c with
    rhs := ← shareCommon c.rhs, proof := ← shareCommon c.proof }
  matchChainExt.modifyState (·.insert matcherName chain)
  return chain

/-- Strategy 11a: rewrite a matcher whose discriminant `d` mentions a variable outside the context of
the abstract hole, such as a value that the run read from the concrete state, into a chain of
`dite`s (`mkMatchChain`). The matcher has one discriminant, a motive that does not depend on it, no
equation name of it, closed patterns `pᵢ`, and at most a final variable pattern:
`match d with | 0 => A | 1 => B | x => C x` becomes
`if h : d = 0 then A else if h : d = 1 then B else C d`. The equations of the matcher prove the
rewrite. Then `wpAbstractCond?` abstracts each condition `d = pᵢ` under the relations of the value
solver, such as `w = 0#8` to `n = 0` for a word `w` with the number `n`. A matcher outside this
class stays as it is. -/
def wpMatchChain? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := goal.withContext do
  let prog := info.prog
  let some m ← liftMetaM <| Meta.matchMatcherApp? prog | return none
  unless m.discrs.size == 1 && m.remaining.isEmpty do return none
  let some outside ← outsideHole? info | return none
  let d := m.discrs[0]!
  unless outside d do return none
  let .lam _ _ T _ := m.motive | return none
  if T.hasLooseBVars then return none
  let some chain ← mkMatchChainCached m.matcherName | return none
  let us := m.matcherLevels.toList
  let args := m.params ++ #[← shareCommon T, d] ++ m.alts
  let rhs ← shareCommon (chain.rhs.instantiateLevelParams chain.levelParams us)
  let prog' ← instantiateRevBetaS (args.foldl (fun e _ => e.bindingBody!) rhs) args
  let hprog := mkAppN (chain.proof.instantiateLevelParams chain.levelParams us) args
  trace[Elab.Tactic.Do.vcgen] "match chain: {prog'}"
  return some (← rewriteProg goal info prog' hprog)

/-- Strategy 11a: abstract the condition of an `ite`, `dite` or `cond`, or a discriminant of a
matcher, that mentions a variable outside the context of the abstract hole, such as a value that the
run read from the concrete state. The value solver gives the abstract value `ad` with `d = ad` under
the relation `Eq`, and the concrete program is rewritten to split on `ad`, so the split of
`wpMatch?` gives the abstract program a condition in the hole's context. If the abstract program is
a given split of the same kind with another condition `ad`, the value solver proves `d = ad`. For the
entry `PureRefinement bc ba True Eq`, the programs `if bc < n then …` and `if ba < n then …` then
split on `ba < n`. The concrete `if` also takes the `Decidable` instance of the given `if`. The guards of the solution are verification conditions. A matcher whose motive depends on its discriminants, or
that names an equation of a discriminant, stays as it is. -/
def wpAbstractCond? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (List MVarId)) :=
    goal.withContext do
  let prog := info.prog
  let isIte := prog.isAppOfArity ``ite 5
  let isDite := prog.isAppOfArity ``dite 5
  let isCond := prog.isAppOfArity ``cond 4
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let outside? ← outsideHole? info
  if outside?.isNone then
    unless prog.getAppFn.isConst && abs.getAppFn.isConstOf prog.getAppFn.constName! &&
      abs.getAppNumArgs == prog.getAppNumArgs do return none
  let abstracts (i : Nat) : VCGenM Bool := do
    let d := prog.getArg! i
    if let some outside := outside? then return outside d
    let ad := abs.getArg! i
    if d.hasExprMVar || ad.hasExprMVar then return false
    unless ← isDefEqS (← Sym.inferType d) (← Sym.inferType ad) do return false
    if isIte || isDite then
      -- The split decides both conditions by one instance.
      return !((← isDefEqS d ad) && (← isDefEqS (prog.getArg! 2) (abs.getArg! 2)))
    return !(← isDefEqS d ad)
  -- The position of the abstracted argument: the condition, or the first discriminant of a matcher
  -- whose motive does not depend on the discriminants.
  let mut idx? : Option Nat := none
  let mut optional := false
  if isIte || isDite || isCond then
    idx? := some 1
    if let some outside := outside? then optional := !outside (prog.getArg! 1)
  else if let some m ← liftMetaM <| Meta.matchMatcherApp? prog then
    let independent ← liftMetaM <| Meta.lambdaTelescope m.motive fun ys body =>
      pure (ys.size == m.discrs.size && !body.hasAnyFVar (ys.map (·.fvarId!)).contains)
    if independent && m.discrInfos.all (·.hName?.isNone) then
      let off := m.params.size + 1
      idx? ← (List.range m.discrs.size).findSomeM? fun i => do
        return if ← abstracts (off + i) then some (off + i) else none
  let some idx := idx? | return none
  let d := prog.getArg! idx
  unless optional || (← abstracts idx) do return none
  let T ← Sym.inferType d
  let l ← Sym.getLevel T
  let v := l.dec.getD Level.zero
  let ad ← if outside?.isSome then shareCommon (← mkFreshExprMVar T) else pure (abs.getArg! idx)
  let eqT ← mkAppNS (← mkConstS ``Eq [l]) #[T]
  let gTy ← mkAppNS (← mkConstS ``Distillery.PureRefinement [v, v])
    #[T, T, d, ad, ← mkConstS ``True, eqT]
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon gTy)
  let same ← pure outside?.isNone <&&> isDefEqS d ad
  let vcs ← if same then
      g.mvarId!.assign (mkLambda `h .default (mkConst ``True) (mkApp2 (mkConst ``Eq.refl [l]) T d))
      pure []
    else if optional then
      let saved ← (saveState : MetaM Meta.SavedState)
      try solvePureRefinement scope scope.pureEnv g.mvarId!
      catch _ => (saved.restore : MetaM Unit); return none
    else solvePureRefinement scope scope.pureEnv g.mvarId!
  let ad ← instantiateMVarsS ad
  if outside?.any (· ad) || ad.hasExprMVar || (ad == d && !same) then return none
  -- `hc : d = ad`
  let hc := mkApp g (mkConst ``True.intro)
  let fn := prog.getAppFn
  let w ← Sym.getLevel (← Sym.inferType prog)
  let args := prog.getAppArgs
  let (prog', hprog) ← if !(isIte || isDite) then do
      -- `cond` and matchers: replace the argument by `congrArg`.
      let prog' ← mkAppNS fn (args.set! idx ad)
      let progTy ← Sym.inferType prog
      let motive := mkLambda `z .default T (mkAppN fn (args.set! idx (mkBVar 0)))
      pure (prog', mkApp6 (mkConst ``congrArg [l, ← Sym.getLevel progTy]) T progTy d ad motive hc)
    else do
      let α := args[0]!
      let inst ← if outside?.isSome then mkAppNS (← mkConstS ``Classical.propDecidable) #[ad]
        else pure (abs.getArg! 2)
      if isIte then
        let prog' ← mkAppNS fn #[α, ad, inst, args[3]!, args[4]!]
        let rflT := mkLambda `h .default ad (mkApp2 (mkConst ``Eq.refl [w]) α args[3]!)
        let rflE := mkLambda `h .default (mkNot ad) (mkApp2 (mkConst ``Eq.refl [w]) α args[4]!)
        pure (prog', mkAppN (mkConst ``ite_congr [w])
          #[α, d, ad, args[3]!, args[4]!, args[3]!, args[4]!, args[2]!, inst, hc, rflT, rflE])
      else do
        -- `dite d t e` becomes `dite ad (fun h => t (hc ▸ h)) (fun h => e (hc ▸ h))`.
        let notD ← mkAppNS (← mkConstS ``Not) #[d]
        let notAd ← mkAppNS (← mkConstS ``Not) #[ad]
        let hNot := mkApp6 (mkConst ``congrArg [1, 1]) (mkSort 0) (mkSort 0) d ad (mkConst ``Not) hc
        let castT ← shareCommon (mkApp4 (mkConst ``Eq.mpr [0]) d ad hc (mkBVar 0))
        let castE ← shareCommon (mkApp4 (mkConst ``Eq.mpr [0]) notD notAd hNot (mkBVar 0))
        let t' ← mkLambdaS `h .default ad (← mkAppS args[3]! castT)
        let e' ← mkLambdaS `h .default notAd (← mkAppS args[4]! castE)
        let prog' ← mkAppNS fn #[α, ad, inst, t', e']
        let rflT := mkLambda `h .default ad (mkApp2 (mkConst ``Eq.refl [w]) α (mkApp t' (mkBVar 0)))
        let rflE := mkLambda `h .default notAd (mkApp2 (mkConst ``Eq.refl [w]) α (mkApp e' (mkBVar 0)))
        pure (prog', mkAppN (mkConst ``dite_congr [w])
          #[d, ad, α, args[2]!, inst, args[3]!, t', args[4]!, e', hc, rflT, rflE])
  let g' ← rewriteProg goal info prog' hprog
  trace[Elab.Tactic.Do.vcgen] "abstract condition: {d} ↦ {ad}"
  return some (g' :: vcs)

/-- Strategy 11b: split an `ite`/`dite`/`cond`/match program, or iota-reduce a matcher with a
concrete discriminant. -/
def wpMatch? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (List MVarId)) := do
  let some splitInfo ← liftMetaM <| Lean.Elab.Tactic.Do.getSplitInfo? info.prog | return none
  if let some (prog', prf) ← reduceMatchByEq? scope splitInfo info.prog then
    let_expr c@PartialOrder.rel α inst pre _ := (← goal.getType) | return none
    let rhs' ← mkAppNS (← mkAppNS info.head (info.args.set! WRPApp.progIdx prog')) info.excessArgs
    let target' ← mkAppNS c #[α, inst, pre, rhs']
    let rhsC := mkAppN (mkAppN info.head (info.args.set! WRPApp.progIdx (.bvar 0))) info.excessArgs
    let C := mkLambda `p .default info.Prog (mkApp4 c α inst pre rhsC)
    return some [← replaceTargetCongr goal info.Prog info.prog prog' C target' prf]
  let rule ← mkBackwardRuleForSplitCached splitInfo info
  let (goal, filled) ← fillAbstractHole goal info
  let .goals goals ← Profile.measure (fun _ => "apply split") <|
      rule.applyChecked goal m!"split rule for{indentExpr info.prog}"
    | throwError "Failed to apply split rule for {indentExpr info.prog}"
  restoreHoleScope filled
  return some goals

/-- Strategy 11c: zeta-unfold a local let-bound fvar used as the program head. -/
def wpFVarZeta? (goal : MVarId) (info : WRPApp) :
    VCGenM (Option MVarId) := do
  let f := info.prog.getAppFn
  let some fvarId := f.fvarId? | return none
  let some val ← fvarId.getValue? | return none
  trace[Elab.Tactic.Do.vcgen] "fvar-zeta: {(← fvarId.getUserName)}"
  let prog ← shareCommonInc (val.betaRev info.prog.getAppRevArgs)
  return some (← replaceProgDefEq goal info prog)

/-- Record the dead-code goal
`∀ cv av, (∀ R, PureRefinement cv av True R) → ∀ ss, ⊤ ⊑ Q cv av ss` for the postcondition `Q` of
`info`, if a rule dropped `Q` with the open holes `holes`: the rule for a `throw` proves the goal
without its postcondition, and the continuation in `Q` is dead code. The abstract value of the result
`cv` is `av` under every relation `R`. Only a base lattice `Prop` has the goal. -/
def recordDeadPost (info : WRPApp) (holes : Array MVarId) : VCGenM Unit := do
  let n := info.excessArgs.size
  let relTy ← mkForallS `c .default info.Value (← mkForallS `a .default info.AValue (← mkSortS .zero))
  let some ty ← withLocalDeclD `cv info.Value fun cv => withLocalDeclD `av info.AValue fun av => do
      let cv ← mkFVarS cv.fvarId!
      let av ← mkFVarS av.fvarId!
      let some goal ← forallBoundedTelescope info.Pred n fun ss B => do
          unless B.isProp do return none
          let ss ← ss.mapM (mkFVarS ·.fvarId!)
          let body ← betaS (← instantiateMVarsS info.args[20]!) (#[cv, av] ++ ss)
          let top ← mkAppOptM ``Lean.Order.top #[mkSort 0, none]
          let goal ← shareCommon (← mkAppM ``PartialOrder.rel #[top, body])
          return some (← mkForallFVarsS ss goal)
        | return none
      let entry ← withLocalDeclD `R relTy fun R => do
        let R ← mkFVarS R.fvarId!
        mkForallFVarsS #[R] (← mkEntryType info.Value info.AValue cv av R)
      return some (← mkForallFVarsS #[cv, av] (← mkForallS `h .default entry goal))
    | return
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon ty) `dead
  deadCandidatesExt.modifyState
    (·.push { goal := g.mvarId!, holes, aValue := info.AValue, value := info.Value })
  trace[Elab.Tactic.Do.vcgen] "dead postcondition of {info.prog}"

/-- Stop or raise on a program with no applicable spec. With `errorOnMissingSpec` (default), raise a
hard error naming the program and the candidate specs; otherwise stop and emit the goal as a VC. -/
def stopOrErrorOnMissingSpec (prog monad : Expr) (thms : Array SpecTheorem) :
    VCGenM SolveResult := do
  unless (← read).errorOnMissingSpec do
    return .stop (.noSpecFound prog monad thms)
  if thms.isEmpty then
    throwError "No spec found for program {prog}."
  else
    throwError "No spec applicable to program {prog} in monad {monad}. \
      Candidates were {thms.map (·.proof)}."

/-- True iff the program matches the `until` pattern, in which case VC generation stops at this
goal. -/
def matchesUntilPattern (prog : Expr) : VCGenM Bool := do
  let some pat := (← read).untilPat? | return false
  if (← pat.match? prog).isSome then
    trace[Elab.Tactic.Do.vcgen] "`until` pattern matched program {prog}; stopping"
    return true
  return false

/--
Apply the selected `@[spec]` theorem `thm` to a spec-ready program `info.prog`. `none` when no
backward rule fits the goal's monad, or when the rule does not apply.
-/
def applySpec (scope : Scope) (goal : MVarId) (info : WRPApp) (thm : SpecTheorem)
    (filledGoal : MVarId) (filled : Option (MetavarDecl × Array Expr × Expr))
    (postHoles : Array MVarId) : VCGenM (Option SolveResult) := do
  let some specRule ←
    try
      mkBackwardRuleFromSpecCached thm info |>.run
    catch ex =>
      throwError "Failed to construct rule {thm.proof} for {indentExpr info.prog}\n\
        error: {ex.toMessageData}\n\
        target:{indentExpr (← goal.getType)}\n\
        Pred:{indentExpr info.Pred}\n\
        excessArgs: {info.excessArgs}"
    | return none
  trace[Elab.Tactic.Do.vcgen] "Applying spec {thm.proof} for {info.prog}. Excess args: {info.excessArgs}"
  let mark ← (Profile.start : BaseIO _)
  let res ← SymUnify.BackwardRule.applyChecked specRule filledGoal
      m!"spec rule for{indentExpr info.prog}"
  Profile.stop mark fun _ =>
    s!"apply {if res matches .goals _ then "" else "failed "}{thm.proof.key}"
  let .goals goals := res | return none
  Profile.measure (fun _ => "restore hole scope") <| restoreHoleScope filled
  -- A hole of the postcondition that no new goal mentions belongs to dead code.
  let dropped ← if postHoles.isEmpty then pure #[] else
      Profile.measure (fun _ => "dead-code check") do
    let mut mentioned : CollectMVars.State := {}
    for g in goals do
      mentioned := (← instantiateMVarsS (← g.getType)).collectMVars mentioned
    postHoles.filterM fun h => do
      return !(← h.isAssigned) && !mentioned.result.contains h
  unless dropped.isEmpty do recordDeadPost info dropped
  return some (.goals scope goals)

/--
Handle a spec-ready program `info.prog`: apply the highest-priority `@[spec]` theorem whose backward
rule applies to the goal.

A candidate is passed over when no rule fits the goal's monad or when the rule does not apply, so a
spec guarded by an instance the call site does not provide gives way to a less general one, as does a
spurious candidate of the over-approximating discrimination tree.
-/
def applySpecs (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM SolveResult := goal.withContext do
  let candidates ← SpecTheorems.findSpecs scope.specs info.prog
  if candidates.isEmpty then return ← stopOrErrorOnMissingSpec info.prog info.M candidates
  let postHoles ← openHoles info.args[20]!
  let saved ← (saveState : MetaM Meta.SavedState)
  let (filledGoal, filled) ← Profile.measure (fun _ => "fill hole") <| fillAbstractHole goal info
  for thm in candidates do
    if let some res ← applySpec scope goal info thm filledGoal filled postHoles then
      return res
    trace[Elab.Tactic.Do.vcgen] "Failed to apply spec {thm.proof} for {info.prog}"
  -- The run restores the state only when it stops on a goal that no spec solves, so solving never
  -- backtracks.
  unless (← read).errorOnMissingSpec do (saved.restore : MetaM Unit)
  if info.prog.hasAnyFVar scope.substs.contains then
    -- The program is the argument at index 7 of the `wp` application.
    let r ← goal.withContext do
      (← runSubsts scope (simpWPArgs WRPApp.progIdx (WRPApp.progIdx + 1)) (← goal.getType)).toSimpGoalResult goal
    if let .goal g := r then
      burnOne
      return .goals scope [g]
  stopOrErrorOnMissingSpec info.prog info.M candidates

/--
The main VC generation step. Operates on a plain `MVarId` with no knowledge of grind.
Returns `.goals subgoals` when the goal was decomposed, or a classification result
(`.noEntailment`, `.noProgramOrLatticeFoundInTarget`, etc.) when no further decomposition is
possible.

The function performs the following steps in order:

1. **Forall introduction**: If the target is a `∀`, simp it and introduce binders.
2. **Target-let handling**: zeta-substitute duplicable top-level lets, otherwise introduce them.
3. **Triple unfolding**: If the target is `⦃P⦄ x ⦃Q; E⦄`, unfold into `P ⊑ wp x Q E`.
4. **Syntactic rfl**: close `pre ⊑ rhs` by `PartialOrder.rel_refl` when both sides unify.
5. **Embedded pure precondition introduction**: lift a `⌜φ⌝` precondition into the local
   context, before state-argument introduction would apply it to the introduced arguments.
   Split an `ite`/`dite`/`cond`/match precondition with `assertionMatch?`.
6. **State-argument introduction**: If the lattice carrier is a function type
   `σ₁ → ... → σₙ → Base`, introduce all excess state arguments.
7. **Bare pure precondition introduction**: on the `Prop` lattice, replace a `True`
   precondition by `⊤` and lift any other precondition into the local context.
8. **Lattice decomposition**: decompose a lattice connective on the RHS with `splitLatticeOp?`,
   or split an `ite`/`dite`/`cond`/match RHS with `assertionMatch?`.
9. **Lifted-hypothesis discharge**: close a residual `pre ⊑ ⌜φ⌝` entailment against the most
    recently lifted precondition `h : φ` in the local context, cached in `Scope.lastLiftedPre?`.
10. **WP decomposition**: when the RHS is `wp e post eposts s₁ ... sₙ`, in order:
    introduce/zeta program-head lets, split `ite`/`dite`/match, zeta-unfold fvar program heads,
    reduce projection heads, and finally apply a registered `@[spec]` theorem.
-/
public def solve (scope : Scope) (goal : MVarId) : VCGenM SolveResult := goal.withContext do
  checkSystem "vcgen"
  if ← outOfFuel then return .stop .outOfFuel
  let target ← goal.getType
  trace[Elab.Tactic.Do.vcgen] "🎯 Target: {target}"

  -- Phase 1: simplify `target` until it is of the form `pre ⊑ rhs`.
  if let some g ← consumeMData? goal target then return .goals scope [g]
  if let some g ← consumeBinderNameHint? goal target then return .goals scope [g]
  if let some (scope, gs) ← forallIntro? scope goal target then return .goals scope gs
  if let some g ← targetLetIntro? goal target then return .goals scope [g]
  if let some g ← tripleUnfold? goal target then return .goals scope [g]
  if let some g ← bareWPToLe? goal target then return .goals scope [g]
  if let some gs ← liftedHypBare? scope goal target then return .goals scope gs
  if let some g ← instantiateGoal? goal target then return .goals scope [g]

  let_expr PartialOrder.rel α _ pre rhs := target
    | return .stop (.noEntailment target)

  -- Phase 2: close reflexive goals, then drive `pre` toward `⊤`, lifting any pure content so a
  -- later spec application sees a `⊤` precondition.
  if let some gs ← rfl? goal then return .goals scope gs
  if let some (scope, gs) ← normalizePre? scope goal α pre target then return .goals scope gs

  -- Collect new local specs before any strategy that may emit multiple subgoals
  -- (`wpMatch?`, `splitLatticeOp?`) or apply a registered spec (`applySpec`).
  let scope ← scope.collectLocalSpecs goal

  -- Phase 3: shape the `rhs` (decompose a lattice connective, an `ite`/`dite`/`cond`/match or a
  -- forall, then discharge a residual entailment against the lifted hypothesis).
  if let some g ← rhsLet? scope goal rhs then return .goals scope [g]
  if let some gs ← wpPostJump? scope goal rhs then return .goals scope gs
  if let some gs ← splitLatticeOp? goal rhs then return .goals scope gs
  if let some gs ← assertionMatch? scope goal target (inPre := false) then return .goals scope gs
  if let some gs ← splitForallLe? goal rhs then return .goals scope gs
  if let some g ← rhsExistsIntro? goal α pre rhs then return .goals scope [g]
  if let some gs ← liftedHyp? scope goal α pre rhs then return .goals scope gs

  -- Phase 4: wp decomposition. The program-shape steps below all consume one unit of fuel
  -- (the `stepLimit` config option) when they make progress.
  if let some info := isWRPApp? rhs then
    trace[Elab.Tactic.Do.vcgen] "📜 Program: {info.prog}"
    -- Stop if the program matches the `until` pattern.
    if ← matchesUntilPattern info.prog then
      return .stop (.untilPatternMatched info.M)
    if let some g ← wpConsumeMData? goal info then
      return .goals scope [g]
    if let some g ← wpPostponedHole? scope.specs goal info then
      return .goals scope [g]
    if let some g ← wpReduceHead? goal info then
      burnOne
      return .goals scope [g]
    if let some g ← wpReduceAbs? goal info then
      burnOne
      return .goals scope [g]
    if let some (scope, gs) ← wpJoinPoint? scope goal info then
      burnOne
      return .goals scope gs
    if let some gs ← wpHaveAbs? scope goal info then
      burnOne
      return .goals scope gs
    if let some (scope, gs) ← wpLet? scope goal info then
      burnOne
      return .goals scope gs
    if let some gs ← wpSimpStateArgs? scope goal info then
      return .goals scope gs
    if let some g ← wpMatchChain? goal info then
      return .goals scope [g]
    if let some gs ← wpAbstractCond? scope goal info then
      return .goals scope gs
    if let some gs ← wpWeakenPost? goal info then
      return .goals scope gs
    if let some gs ← wpMatch? scope goal info then
      burnOne
      return .goals scope gs
    if let some gs ← wpAbsJump? scope goal info then
      burnOne
      return .goals scope gs
    if let some gs ← wpJump? scope goal info then
      burnOne
      return .goals scope gs
    if let some g ← wpFVarZeta? goal info then
      burnOne
      return .goals scope [g]
    let f := info.prog.getAppFn
    if f.isConst || f.isFVar then
      burnOne
      return ← applySpecs scope goal info
    return ← stopOrErrorOnMissingSpec info.prog info.M #[]

  return .stop (.noProgress pre rhs)


end Distillery.Tactic.Distill
