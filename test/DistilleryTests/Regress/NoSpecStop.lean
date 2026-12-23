import DistilleryTests.Setup.Blocks

/-!
# A run that stops on a goal that no spec solves

In `prog`, the continuation of `decC` has the abstract program `?k z`, a hole applied to the
variable `z` of the flag. The run fills `?k z` with a fresh hole before it tries the specs of
`modifyIf (fun _ => 1 = 1) f`. The only candidate `RefSpec.clear_true` fails on the guard. With
`errorOnMissingSpec := false`, the run stops on this goal and emits it as a verification condition.
The run restores the state before the fill, so the condition shows the hole `?k z` unfilled.

The test pins the deviation "synthesis holes in their context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks.NoSpecStop

variable {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}

@[local distill] theorem RefSpec.clear_true :
    ⦃fun s => True ∧ Q () () ⟨s.r, false⟩⦄
      (modifyIf (fun _ => True) fun s => ⟨s.r, false⟩) ⪯[ofStateRepr view]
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

/--
error: synth_def: unsolved goals:
case vc1
s✝ : CS
x✝¹ : Bool
x✝ : PureRefinement (s✝.r - 1 == 0) x✝¹ True Eq
⊢ wrp (ofStateRepr view) (modifyIf (fun x => 1 = 1) fun s => { r := s.r, zf := false }) (?m.55 x✝¹)
    (fun x x_1 x_2 => True) (fun l l' x => l = l', PUnit.unit) { r := s✝.r - 1, zf := s✝.r - 1 == 0 }
-/
#guard_msgs in
synth_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill (errorOnMissingSpec := false) [prog]

end Distillery.Blocks.NoSpecStop
