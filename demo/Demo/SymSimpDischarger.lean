import Lean.Elab.Tactic.Grind.SimprocDSL
import Lean.Meta.Tactic.Grind.Main

/-!
# The discharger `self_or_grind`

The `sym_simp_synth` steps of the demo close a side condition of a rule by `Sym.simp`, and else by
`grind`. The frame steps need `grind`: `store_load_comm` moves a load before a store under the
condition `Apart r a n r' b n'`, for example `Apart .frame (sp - 16#64) 8 .frame (sp - 8#64) 8`.
`grind` proves it from `Apart.of_sub` with its ring solver. `Sym.simp` would need `arith`, and
`arith` in a variant also normalizes the arithmetic of the programs.

`sym_simp_synth` runs a variant without a goal, so core's discharger `grind` closes no side
condition there. `self_or_grind` runs `grind` on a goal of its own.
-/

open Lean Meta Elab

namespace Distillery.Kraken

/-- Discharges a side condition by `Sym.simp`, and else by `grind`. -/
syntax (name := symDischSelfOrGrind) "self_or_grind" : sym_discharger

/-- Discharge a side condition by `Sym.simp`, and else by `grind`. -/
def dischargeSimpSelfOrGrind (params : Grind.Params) : Sym.Simp.Discharger := fun e => do
  match ← Sym.Simp.dischargeSimpSelf e with
  | r@(.solved ..) => return r
  | _ =>
    let g ← mkFreshExprMVar e
    let r ← Grind.main g.mvarId! params
    if r.failure?.isNone then return .solved (← instantiateMVars g) true
    return .failed true

@[sym_discharger symDischSelfOrGrind]
def elabDischSelfOrGrind : Tactic.Grind.SymDischargerElab := fun _ => do
  return dischargeSimpSelfOrGrind (← Grind.mkDefaultParams {})

end Distillery.Kraken
