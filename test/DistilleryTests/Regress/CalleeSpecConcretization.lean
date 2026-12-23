import DistilleryTests.Setup.Blocks

/-!
# A callee spec under another concretization, with a continuation

The rule `RefSpec.wrap` refines `wrap c` under `ofStateRepr view` with the precondition
`wrp (ofStateRepr view₂) c a Q E`, a goal under another concretization. The spec `inner_view₂` of
the callee fills the hole of `innerC`, and the run continues with `pure (1 + 1)`, the continuation of
the caller that the rule passes to the callee as its postcondition `Q`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.CalleeSpecConcretization


def view₂ (s : CS) : BitVec 64 := s.r

def wrap {σ α : Type} (x : BlockM σ α) : BlockM σ α := x

theorem RefSpec.wrap {c : BlockM CS Unit} {a : BlockM (BitVec 64) Unit}
    {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃wrp (ofStateRepr view₂) c a Q E⦄ (CalleeSpecConcretization.wrap c) ⪯[ofStateRepr view] (CalleeSpecConcretization.wrap a) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_refl⟩

noncomputable def innerC : BlockM CS Unit := setC 7

distill_def inner (v : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq⦄ innerC ⪯[ofStateRepr view] inner
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [innerC]

@[distill] theorem inner_view₂ (v : BitVec 64) :
  ⦃fun t => PureRefinement t.r v True Eq⦄ innerC ⪯[ofStateRepr view₂] inner
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := inner.synth_spec v

distill_def outer (v : BitVec 64) : BlockM (BitVec 64) Nat from
  ⦃fun t => PureRefinement t.r v True Eq⦄ (do wrap innerC; pure (1 + 1)) ⪯[ofStateRepr view] outer
    ⦃fun x y _ => x = y; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.wrap]

/--
info: def Distillery.Blocks.CalleeSpecConcretization.outer : BlockM (BitVec 64) Nat :=
do
  wrap inner
  pure 2
-/
#guard_msgs in
#print outer

end Distillery.Blocks.CalleeSpecConcretization
