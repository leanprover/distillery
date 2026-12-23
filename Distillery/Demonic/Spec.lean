module

public import Distillery.Demonic.WP

/-!
# The specs of the `Demonic` primitives

The `@[spec]` triples of `fail`, `magic`, `select`, `unknown`, `assert` and `assume`. The
precondition of each spec is the `wp` of the primitive.
-/

public section

open Std.WP Lean.Order

namespace Distillery.Demonic

@[spec] theorem Spec.fail {α : Type} {Q : α → Prop} {E : EStack⟨⟩} :
    ⦃⊥⦄ (fail : Demonic α) ⦃Q; E⦄ := ⟨bot_le _⟩

@[spec] theorem Spec.magic {α : Type} {Q : α → Prop} {E : EStack⟨⟩} :
    ⦃True⦄ (magic : Demonic α) ⦃Q; E⦄ := ⟨fun h => by rw [wp_magic_eq]; exact h⟩

@[spec] theorem Spec.select {α : Type} (p : α → Prop) {Q : α → Prop} {E : EStack⟨⟩} :
    ⦃∀ a, p a → Q a⦄ select p ⦃Q; E⦄ := ⟨fun h => by rw [wp_select_eq]; exact h⟩

@[spec] theorem Spec.unknown {α : Type} {Q : α → Prop} {E : EStack⟨⟩} :
    ⦃∀ a, Q a⦄ (unknown : Demonic α) ⦃Q; E⦄ := ⟨fun h => by rw [wp_unknown_eq]; exact h⟩

@[spec] theorem Spec.assert (g : Prop) {Q : Unit → Prop} {E : EStack⟨⟩} :
    ⦃g ∧ Q ()⦄ assert g ⦃Q; E⦄ := ⟨fun h => by rw [wp_assert_eq]; exact h⟩

@[spec] theorem Spec.assume (g : Prop) {Q : Unit → Prop} {E : EStack⟨⟩} :
    ⦃g → Q ()⦄ assume g ⦃Q; E⦄ := ⟨fun h => by rw [wp_assume_eq]; exact h⟩

end Distillery.Demonic
