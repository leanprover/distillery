module

public import Distillery.Tactic.Distill.Shim
public import Distillery.Tactic.Distill.PureRefinement
public import Distillery.Tactic.Distill.Holes
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS

/-!
# Dead code

A rule can close a goal without the program of one of its parts. For `throw e >>= k`, the rule for
`throw` drops the postcondition, and no goal reaches the hole of the abstract continuation. The run
records the dropped goal as a `DeadCandidate`, and the driver runs a candidate whose holes are still
open after the worklist is empty. The proof of a candidate is discarded, and the run assigns its holes.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

/-- A goal for dead code: its proof is discarded, and it serves the synthesis of its open holes.
`aValue` and `value` are the abstract and the concrete result types of the program that dropped the
postcondition. `scope` is the scope of the goal that recorded the candidate. -/
structure DeadCandidate where
  goal : MVarId
  scope : Scope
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
def recordDead (scope : Scope) (ty : Expr) : VCGenM Unit := do
  let some (aValue, value) := programResultTypes? ty | return
  let holes ← openHoles ty
  if holes.isEmpty then return
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon ty) `dead
  deadCandidatesExt.modifyState (·.push { goal := g.mvarId!, scope, holes, aValue, value })
  trace[Elab.Tactic.Do.vcgen] "dead branch {ty}"

/-- Record the goal `B` without the propositions among `ys`, for a goal `target := ∀ ys, B` that the
simplification of its hypotheses closes. For `true = false → ⊤ ⊑ wrp γ y ?ay Q E s`, the dead-code goal
is `⊤ ⊑ wrp γ y ?ay Q E s`. -/
def recordVacuous (scope : Scope) (target : Expr) : VCGenM Unit := do
  let some ty ← forallTelescope target fun ys B => do
      let xs ← ys.filterM fun y => return !(← Meta.isProp (← y.fvarId!.getType))
      if xs.size == ys.size then return none
      let ty ← mkForallFVarsS xs B
      if ty.hasAnyFVar fun x => ys.any (·.fvarId! == x) then return none
      return some ty
    | return
  recordDead scope ty

/-- Record the dead-code goal
`∀ cv av, (∀ R, PureRefinement cv av True R) → ∀ ss, ⊤ ⊑ Q cv av ss` for the postcondition `Q` of
`info`, if a rule dropped `Q` with the open holes `holes`: the rule for a `throw` proves the goal
without its postcondition, and the continuation in `Q` is dead code. The abstract value of the result
`cv` is `av` under every relation `R`. Only a base lattice `Prop` has the goal. -/
def recordDeadPost (scope : Scope) (info : WRPApp) (holes : Array MVarId) : VCGenM Unit := do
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
    (·.push { goal := g.mvarId!, scope, holes, aValue := info.AValue, value := info.Value })
  trace[Elab.Tactic.Do.vcgen] "dead postcondition of {info.prog}"

/-- Assign `default` to the holes that the run of the candidate `c` created and left open, if their types
are inhabited. No goal constrains such a hole: for `⊤ ⊑ wrp γ (pure c) ?a Q E` with a value rule that
relates `c` to every abstract value, the run assigns `?a := pure ?v` and leaves `?v` open. -/
def DeadCandidate.assignDefaults (c : DeadCandidate) : VCGenM Unit := do
  let postponed ← waitingHolesExt.getState
  let mut todo ← getMVars (← instantiateMVarsS (← c.goal.getType))
  repeat
    let some h := todo.back? | break
    todo := todo.pop
    if let some d ← getDelayedMVarAssignment? h then
      todo := todo ++ (← getMVars (← instantiateMVarsS (mkMVar d.mvarIdPending)))
      continue
    if !((← h.getKind) matches .natural) || c.holes.contains h || postponed.contains h then continue
    trace[Elab.Tactic.Do.vcgen] "default for the dead hole {mkMVar h}"
    h.withContext do
      let type ← instantiateMVarsS (← h.getType)
      let u ← Sym.getLevel type
      if let .some inst ← trySynthInstance (mkApp (mkConst ``Inhabited [u]) type) then
        h.assign (← shareCommon (mkApp2 (mkConst ``default [u]) type inst))

end Distillery.Tactic.Distill
