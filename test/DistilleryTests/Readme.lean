import Distillery

/-!
# The example of `README.md`

The declarations and the printed program `progN` are the ones of the section "Example".
-/

open Std.WP Lean.Order Distillery

namespace DistilleryTests.Readme

@[distill_pure] theorem abs_add {a b : UInt64} {x y : Nat} {P₁ P₂ : Prop}
    (h₁ : PureRefinement a x P₁ (UInt64.toNat · = ·)) (h₂ : PureRefinement b y P₂ (UInt64.toNat · = ·)) :
    PureRefinement (a + b) (x + y) (P₁ ∧ P₂ ∧ x + y < 2 ^ 64) (UInt64.toNat · = ·) :=
  fun ⟨hP₁, hP₂, h⟩ => by
    simp only [← h₁ hP₁, ← h₂ hP₂] at h ⊢
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

@[distill_pure] theorem abs_seven : PureRefinement (7 : UInt64) 7 True (UInt64.toNat · = ·) :=
  fun _ => rfl

noncomputable def prog : Demonic UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)

distill_def progN : Demonic Nat from
  ⦃True⦄ prog ⪯[Concretization.id] progN ⦃(⌜UInt64.toNat · = ·⌝)⦄
  using [prog]

/--
info: def DistilleryTests.Readme.progN : Demonic Nat :=
do
  let x ←
    do
      Demonic.assert True
      pure 7
  let x ←
    do
      Demonic.assert (x + 7 < 2 ^ 64)
      pure (x + 7)
  Demonic.assert (x + 7 < 2 ^ 64)
  pure (x + 7)
-/
#guard_msgs in
#print progN

set_option experimental.vcgen true

theorem progN_spec : ⦃True⦄ progN ⦃fun r => ⌜r = 21⌝⦄ := by
  vcgen [progN] with finish

theorem prog_spec : ⦃True⦄ prog ⦃fun r => ⌜r.toNat = 21⌝⦄ := by
  have h := Refinement.transport progN.synth_spec progN_spec
  vcgen [h] with finish

end DistilleryTests.Readme
