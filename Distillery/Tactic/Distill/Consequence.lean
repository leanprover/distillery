module

public import Distillery.Tactic.Distill.Shim
public import Distillery.Tactic.Distill.PureRefinement
import Lean.Meta.Sym.AbstractS
import Lean.Elab.Tactic.Do.VCGen.Split
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS
import Lean.Meta.Sym.InstantiateS

/-!
# The postcondition of a split

A split copies its postcondition `Q` into each branch. If `Q` contains a program, `wpWeakenPost?`
applies the rule of consequence, so the branches prove a hypothesis `?H`, and the run proves `Q` once
under `?H`. This step is a cut with the intermediate assertion `?H`, as a join point of `vcgen +jp`: the
leaves are jumps, and `finalizeJoinPoint` assigns `?H` after the last jump.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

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
def wpWeakenPost? (scope : Scope) (goal : MVarId) (info : WRPApp) : VCGenM (Option (List MVarId)) :=
    goal.withContext do
  let some _ ← liftMetaM <| Lean.Elab.Tactic.Do.getSplitInfo? info.prog | return none
  let Q ← instantiateMVarsS info.args[20]!
  unless (Q.find? (·.isConstOf ``Distillery.wrp)).isSome do return none
  -- A jump to a join point shares the continuation already, and the spec of the join point states
  -- the postcondition `Q`.
  if info.prog.hasAnyFVar scope.absJoinPoints.contains then return none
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
  let args ← rhs.getAppArgs.mapM (reduceHead ·)
  let pf ← shareCommon (← mkFreshExprSyntheticOpaqueMVar rhs)
  goal.assign (mkApp3 (mkConst ``le_of_holds) pre rhs pf)
  modify fun s => { s with
    pendingJoinPoints := s.pendingJoinPoints.modify jp.rhsGoal fun (jp, jumps) =>
      (jp, jumps.push { proof := pf.mvarId!, args, scope }) }
  trace[Elab.Tactic.Do.vcgen] "postcondition jump: {rhs}"
  return some []

end Distillery.Tactic.Distill
