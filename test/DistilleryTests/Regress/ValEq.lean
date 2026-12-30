import DistilleryTests.Setup.Blocks

/-!
# A given abstract value that differs from the computed one

The postcondition states the abstract value `v + 0` of the register. The solver computes `v`. The
solution meets `v + 0` by `PureRefinement.of_abs_eq`, and the verification condition `v = v + 0`
goes to `grind`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ValEq

distill_def done (v : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq⦄ (pure () : BlockM CS Unit) ⪯[ofStateRepr view] done
    ⦃fun _ _ t => PureRefinement t.r (v + 0) True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  with finish

example : done = pure () := rfl

end Distillery.Blocks.ValEq
