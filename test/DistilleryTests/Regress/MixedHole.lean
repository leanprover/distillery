import DistilleryTests.Setup.Blocks

/-!
# Holes applied to a closed argument and a variable, or to a pair of variables

The body of a `FixLoop` loop has the type `Unit → β → m (ForInStep β)`, so the abstract body is
the hole `?fa () a`, and a loop value of pair type is split into `?fa () (a₁, a₂)`. The run
rewrites such a hole to a hole applied to its free variables: the closed argument `()` of type
`Unit` is dropped, and the pair contributes its fields. A nested pair `(a₁, (a₂, a₃))` contributes
`a₁`, `a₂` and `a₃`, each through its chain of projections.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.MixedHole

@[local distill_pure] distill_congr abs_pair Prod.mk

distill_def unitArg (v : BitVec 64) : BlockM (BitVec 64) (BitVec 64) from
  ⦃(⊤ : CS → Prop)⦄
    (forIn FixLoop.mk v fun _ c => do setC 7; pure (ForInStep.yield c)) ⪯[ofStateRepr view] unitArg
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

example (v : BitVec 64) : unitArg v = forIn FixLoop.mk v fun _ a =>
    (do modifyIf (fun _ => True) fun _ => 7; pure (ForInStep.yield a)) := rfl

distill_def pairArg (v : BitVec 64) : BlockM (BitVec 64) (BitVec 64 × BitVec 64) from
  ⦃(⊤ : CS → Prop)⦄
    (forIn FixLoop.mk (v, v) fun _ c => do setC 7; pure (ForInStep.yield (c.2, c.1)))
    ⪯[ofStateRepr view] pairArg
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

example (v : BitVec 64) : pairArg v = forIn FixLoop.mk (v, v) fun _ a =>
    (do modifyIf (fun _ => True) fun _ => 7; pure (ForInStep.yield (a.2, a.1))) := rfl

distill_def nestedArg (v : BitVec 64) : BlockM (BitVec 64) (BitVec 64 × BitVec 64 × BitVec 64) from
  ⦃(⊤ : CS → Prop)⦄
    (forIn FixLoop.mk (v, v, v) fun _ c => do setC 7; pure (ForInStep.yield (c.2.2, c.1, c.2.1)))
    ⪯[ofStateRepr view] nestedArg
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

example (v : BitVec 64) : nestedArg v = forIn FixLoop.mk (v, v, v) fun _ a =>
    (do modifyIf (fun _ => True) fun _ => 7; pure (ForInStep.yield (a.2.2, a.1, a.2.1))) := rfl

end Distillery.Blocks.MixedHole
