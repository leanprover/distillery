import DistilleryTests.Setup.Blocks

/-!
# The hole of a vacuous branch

The rule `RefSpec.condB` of the branch `condB c x y` on the state has a premise for each branch,
`b = true → wrp … x ax …` and `b = false → wrp … y ay …`, and the value solver gives the value `b`
of the condition. For `condB (fun _ => true) (setC 1) (setC 2)`, `b` is the literal `true`, and the
second premise `true = false → …` simplifies to `True`. Without the hole `?ay` of `setC 2`,
`synth_def` failed with the error "the value of `vacB` has holes". The same bug left the hole of
the `else` branch of `if true = true then setC 1 else setC 2` open, since the split closes that
branch by its hypothesis `¬true = true`.

The premise of a vacuous branch can also be a triple, as in the rule `RefSpec.pick`.

The run distills such a vacuous branch as dead code, as it distills the continuation of a `throw`:
the run discards the proof of the branch, and the abstract program keeps both branches of the
concrete program. The test pins the deviation "one worklist" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace VacuousBranchTest

def condB {σ α : Type} (c : σ → Bool) (x y : BlockM σ α) : BlockM σ α :=
  fun st => if c st then x st else y st

theorem wp_condB {σ α : Type} (c : σ → Bool) (x y : BlockM σ α) (Q : α → σ → Prop)
    (E : (Lbl → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp (condB c x y) Q E s = if c s then wp x Q E s else wp y Q E s := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq, ExceptT.wp_apply_eq, StateT.wp_apply_eq,
    ExceptT.wp_apply_eq, StateT.wp_apply_eq]
  show wp (if c s then x s else y s) _ _ = _
  cases c s <;> rfl

@[distill] theorem RefSpec.condB {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} {Q : Unit → Unit → CS → Prop}
    {c : CS → Bool} {x y : BlockM CS Unit} {ax ay : BlockM (BitVec 64) Unit} (b : Bool) (P : Prop) :
    ⦃fun t => PureRefinement (c t) b P Eq ∧ P ∧
      (b = true → wrp (ofStateRepr view) x ax Q E t) ∧
      (b = false → wrp (ofStateRepr view) y ay Q E t)⦄
      (VacuousBranchTest.condB c x y) ⪯[ofStateRepr view] (VacuousBranchTest.condB (fun _ => b) ax ay) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_condB] at ht
  obtain ⟨⟨hb, hP, hx, hy⟩, hw⟩ := ht
  have hb : c t = b := hb hP
  rw [wp_condB]
  cases b with
  | true =>
    simp only [hb, ↓reduceIte] at hw ⊢
    exact wrp_transport (P := wrp (ofStateRepr view) x ax Q E) PartialOrder.rel_refl Qa Ea t
      (by simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]; exact ⟨hx rfl, hw⟩)
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact wrp_transport (P := wrp (ofStateRepr view) y ay Q E) PartialOrder.rel_refl Qa Ea t
      (by simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]; exact ⟨hy rfl, hw⟩)

distill_def vacB : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (condB (fun _ => true) (setC 1) (setC 2)) ⪯[ofStateRepr view] vacB
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄

/--
info: def VacuousBranchTest.vacB : BlockM (BitVec 64) Unit :=
condB (fun x => true) (modifyIf (fun x => True) fun x => 1) (modifyIf (fun x => True) fun x => 2)
-/
#guard_msgs in
#print vacB

distill_def vacIte : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (if true = true then setC 1 else setC 2) ⪯[ofStateRepr view] vacIte
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄

/--
info: def VacuousBranchTest.vacIte : BlockM (BitVec 64) Unit :=
if true = true then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2
-/
#guard_msgs in
#print vacIte

noncomputable def one : BlockM CS Unit := setC 1

def pick (a _b : BlockM (BitVec 64) Unit) : BlockM (BitVec 64) Unit := a

theorem RefSpec.pick {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    {a b : BlockM (BitVec 64) Unit}
    (h : ⦃I⦄ (setC 1) ⪯[ofStateRepr view] a ⦃fun _ _ => I; E⦄)
    (_ : true = false → ⦃I⦄ (setC 2) ⪯[ofStateRepr view] b ⦃fun _ _ => I; E⦄) :
    ⦃I⦄ one ⪯[ofStateRepr view] (VacuousBranchTest.pick a b) ⦃fun _ _ => I; E⦄ := h

distill_def vacTriple : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ one ⪯[ofStateRepr view] vacTriple
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.pick (I := fun _ => True)] with finish

/--
info: def VacuousBranchTest.vacTriple : BlockM (BitVec 64) Unit :=
pick (modifyIf (fun x => True) fun x => 1) (modifyIf (fun x => True) fun x => 2)
-/
#guard_msgs in
#print vacTriple

end VacuousBranchTest
