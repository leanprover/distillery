import DistilleryTests.Setup.Blocks

/-!
# A callee spec fills a hole applied to a bound variable

The rule `RefSpec.wrapAll` refines `wrapAll c` to `wrapAll a` with the precondition
`fun t => ∀ v, wrp γ (c v) (a v) Q E t`. For the concrete program `wrapAll fun w => innerC w`, the
run introduces `v` and continues on the goal of `innerC v` with the abstract program `?a v`, a hole
applied to the bound `v`. The spec `inner.synth_spec` of the callee, which `distill_def` registers,
fills the hole by pattern unification: `?a := fun x => inner x`.

The test guards the deviation "synthesis holes in their context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.CalleeSpecBinder

def wrapAll {σ : Type} (x : BitVec 64 → BlockM σ Unit) : BlockM σ Unit := x 0

theorem RefSpec.wrapAll {c : BitVec 64 → BlockM CS Unit} {a : BitVec 64 → BlockM (BitVec 64) Unit}
    {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun t => ∀ v, wrp (ofStateRepr view) (c v) (a v) Q E t⦄
      (CalleeSpecBinder.wrapAll c) ⪯[ofStateRepr view] (CalleeSpecBinder.wrapAll a) ⦃Q; E⦄ :=
  ⟨fun _ h => h 0⟩

noncomputable def innerC (w : BitVec 64) : BlockM CS Unit := setC w

distill_def inner (v w : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq⦄ (innerC w) ⪯[ofStateRepr view] inner
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [innerC]

distill_def outer (v : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun t => PureRefinement t.r v True Eq⦄ (wrapAll fun w => innerC w) ⪯[ofStateRepr view] outer
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.wrapAll]

/--
info: def Distillery.Blocks.CalleeSpecBinder.outer : BlockM (BitVec 64) Unit :=
wrapAll fun x => inner x
-/
#guard_msgs in
#print outer

end Distillery.Blocks.CalleeSpecBinder
