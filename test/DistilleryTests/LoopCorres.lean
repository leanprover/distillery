import Distillery.Demonic
import Distillery.Spec.State
import Distillery.Tactic.Distill.Command

/-!
# Loop refinement in lockstep

`distill` proves with `RefSpec.forIn_fixLoop_lockstep` that a loop over a counter value refines
itself under the relation `Eq` on loop values.
-/

open Std.WP Lean.Order Distillery

/-- A loop over a counter value `i` refines itself, with `Eq` on the loop values. -/
example (n : Nat) : ⦃(⌜0 = 0⌝ : Nat → Prop)⦄
    (forIn FixLoop.mk 0 fun _ i =>
      if i < n then pure (.yield (i + 1)) else pure (.done i) : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)]
    (forIn FixLoop.mk 0 fun _ i =>
      if i < n then pure (.yield (i + 1)) else pure (.done i) : StateT Nat Demonic Nat)
    ⦃fun bc ba => ⌜bc = ba⌝⦄ := by
  distill [RefSpec.forIn_fixLoop_lockstep (CM := StateT Nat Demonic) (AM := StateT Nat Demonic)
    (fun _ X => Concretization.ofStateRel_pred_iSup _ X) (fun bc ba => ⌜bc = ba⌝)]

