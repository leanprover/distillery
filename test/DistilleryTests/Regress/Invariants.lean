import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop

/-!
# Loop invariants in an `invariants` section

The concrete loop has the value `()`, and the abstract loop holds the register `r`. The invariant
`PureRefinement t.r a True Eq` relates the register to the abstract loop value `a`. The solver finds the
initial value `v` of `a` in the precondition.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.Invariants

distill_def lp (v : BitVec 64) : BlockM (BitVec 64) (BitVec 64) from
  ⦃fun t => PureRefinement t.r v True Eq⦄
    (forIn FixLoop.mk () fun _ _ => do setC 7; pure (ForInStep.yield ())) ⪯[ofStateRepr view] lp
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  invariants
  · fun _ _ a t => PureRefinement t.r a True Eq

example (v : BitVec 64) : lp v = forIn FixLoop.mk v fun _ _ =>
    (do modifyIf (fun _ => True) fun _ => 7; pure (ForInStep.yield 7)) := rfl

end Distillery.Blocks.Invariants
