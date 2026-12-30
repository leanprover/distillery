import DistilleryTests.Setup.Blocks

/-!
# A lockstep loop whose body post is a `match`

Regression for `113749a`. The body post of `RefSpec.forIn_fixLoop` is a `match` on the
concrete step. At the `yield` leaf the post applies to a constructor. Core's `instantiateGoal?`
reduces the `match`, and the `PureRefinement` solver assigns the abstract loop value.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.Lockstep

distill_def lp (v : BitVec 64) : BlockM (BitVec 64) (BitVec 64) from
  ⦃(⊤ : CS → Prop)⦄
    (forIn FixLoop.mk v fun _ c => do setC 7; pure (ForInStep.yield c)) ⪯[ofStateRepr view] lp
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

example (v : BitVec 64) : lp v = forIn FixLoop.mk v fun _ a =>
    (do modifyIf (fun _ => True) fun _ => 7; pure (ForInStep.yield a)) := rfl

end Distillery.Blocks.Lockstep
