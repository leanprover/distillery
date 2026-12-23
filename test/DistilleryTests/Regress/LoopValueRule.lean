import DistilleryTests.Setup.Blocks

/-!
# The rule of the initial loop value fixes the abstract loop value

The premise `PureRefinement cinit ainit True Rel` of `RefSpec.forIn_fixLoop_lockstep` assigns the
abstract initial value `ainit`, the abstract loop type and the coupling `Rel`. The value solver
tries the `@[distill_pure]` rules by priority. The identity rule `abs_refl` has low priority, so
the rule `abs_toNat` abstracts the initial value `c` to `c.toNat`, and the abstract loop runs over
`Nat`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.LoopValueRule

def IsNat (c : BitVec 64) (n : Nat) : Prop := c.toNat = n

@[local distill_pure] theorem abs_toNat {c : BitVec 64} : PureRefinement c c.toNat True IsNat :=
  fun _ => rfl

distill_def lp (v : BitVec 64) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄
    (forIn FixLoop.mk v fun _ c => do setC 7; pure (ForInStep.done c)) ⪯[ofStateRepr view] lp
    ⦃fun c a _ => PureRefinement c a True IsNat; (fun l l' _ => l = l', estack⟨⟩)⦄

example (v : BitVec 64) : lp v = forIn FixLoop.mk v.toNat fun _ a =>
    (do modifyIf (fun _ => True) fun _ => 7; pure (ForInStep.done a)) := rfl

end Distillery.Blocks.LoopValueRule
