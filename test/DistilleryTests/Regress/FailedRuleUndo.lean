import DistilleryTests.Setup.Blocks

/-!
# A spec rule that fails after the run filled the hole of the goal

In `prog`, the continuation of `decC` has the abstract program `?k z`, a hole applied to the
variable `z` of the flag. The run fills `?k z` with a fresh hole once, before it tries the spec
rules. The rule `RefSpec.clear_bind` has the highest priority and fails on the guard
`fun _ => 1 = 1`. The failed rule undoes its own assignments, so `RefSpec.bind` meets the filled
hole.

The test pins the deviation "synthesis holes in their context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks.FailedRuleUndo

variable {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}

@[local distill high] theorem RefSpec.clear_bind {k : Unit → BlockM CS Unit}
    {a : BlockM (BitVec 64) Unit} :
    ⦃fun s => wrp (ofStateRepr view) (k ()) a Q E ⟨s.r, false⟩⦄
      (modifyIf (fun _ => True) (fun s => ⟨s.r, false⟩) >>= k) ⪯[ofStateRepr view] a ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at ht
  obtain ⟨hk, hw⟩ := ht
  rw [MonadicWP.wp_bind_eq, wp_modifyIf]
  refine ⟨trivial, wrp_transport (P := wrp (ofStateRepr view) (k ()) a Q E)
    PartialOrder.rel_refl Qa Ea _ ?_⟩
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, view_mk]
  exact ⟨hk, hw⟩

@[local distill] theorem RefSpec.clear (g : CS → Prop) :
    ⦃fun s => g s ∧ Q () () ⟨s.r, false⟩⦄
      (modifyIf g fun s => ⟨s.r, false⟩) ⪯[ofStateRepr view]
          (pure () : BlockM (BitVec 64) Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_pure_eq] at hs
  obtain ⟨⟨hg, hq⟩, hw⟩ := hs
  simp only [wp_modifyIf]
  refine ⟨hg, ?_⟩
  rw [Concretization.post_pi]
  exact ⟨(), hq, hw⟩


noncomputable def prog : BlockM CS Unit := do
  decC
  modifyIf (fun _ => (1 : Nat) = 1) fun s => ⟨s.r, false⟩
  setC 5

distill_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.FailedRuleUndo.progA : BlockM (BitVec 64) Unit :=
do
  let _ ←
    do
      let z ← peek fun a => a - 1 == 0
      modifyIf (fun x => True) fun x => x - 1
      pure z
  pure PUnit.unit
  modifyIf (fun x => True) fun x => 5
-/
#guard_msgs in
#print progA

end Distillery.Blocks.FailedRuleUndo
