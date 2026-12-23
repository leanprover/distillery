import DistilleryTests.Setup.Blocks

/-!
# A callee spec fills the hole of the inner program

The rule `RefSpec.wrap` refines `wrap c` to `wrap a` with the precondition `wrp γ c a Q E`. For the
concrete program `wrap innerC`, the run continues on the goal of `innerC` with the hole `?a`. The
callee `inner` is a `distill_def`, so its spec `inner.synth_spec` has the attribute `distill`, and
the spec assigns `?a := inner`. No other rule applies to `innerC`.

The spec keeps its abstract program schematic, the deviation "schematic abstract program" of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.CalleeSpec

def wrap {σ α : Type} (x : BlockM σ α) : BlockM σ α := x

theorem RefSpec.wrap {c : BlockM CS Unit} {a : BlockM (BitVec 64) Unit}
    {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃wrp (ofStateRepr view) c a Q E⦄ (CalleeSpec.wrap c) ⪯[ofStateRepr view] (CalleeSpec.wrap a) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_refl⟩

noncomputable def innerC : BlockM CS Unit := setC 7

distill_def inner (v : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq⦄ innerC ⪯[ofStateRepr view] inner
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [innerC]

distill_def outer (v : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq⦄ (wrap innerC) ⪯[ofStateRepr view] outer
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.wrap]

/--
info: def Distillery.Blocks.CalleeSpec.outer : BlockM (BitVec 64) Unit :=
wrap inner
-/
#guard_msgs in
#print outer

end Distillery.Blocks.CalleeSpec
