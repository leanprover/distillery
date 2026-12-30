import DistilleryTests.Setup.Blocks

/-!
# A given abstract value and a given precondition that both differ from the solution

The postcondition asks for `PureRefinement (t.r - 1) (v + 0 - 1) True Eq`. The rule `sub` abstracts
`t.r - 1` to `v - 1` under the precondition `0 < v`. The solution meets the abstract value `v + 0 - 1` by
`PureRefinement.of_abs_eq` and the precondition `True` by `PureRefinement.weaken_pre`, whose
abstract value is the one of the goal.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.WeakenPreValEq

@[distill_pure] theorem sub {c x : BitVec 64} {P : Prop} (h : PureRefinement c x P Eq) :
    PureRefinement (c - 1) (x - 1) (P ∧ 0 < x) Eq := fun hp => by
  rw [h hp.1]

distill_def done (v : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq ∧ 0 < v⦄ (pure () : BlockM CS Unit) ⪯[ofStateRepr view] done
    ⦃fun _ _ t => PureRefinement (t.r - 1) (v + 0 - 1) True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  with finish

example : done = pure () := rfl

end Distillery.Blocks.WeakenPreValEq
