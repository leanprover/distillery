module

public import Std.WP

/-!
# Lattice laws

`meet_iSup_le` distributes a meet over a supremum, and `himp_mono_right_of_le` states that `p ⇨ q`
grows with `q`. A map `f` with `PreservesSup' f` takes a supremum to the supremum of its images.
-/

public section

open Lean.Order

namespace Distillery

universe u v w

/-- The map `f` takes a supremum to the supremum of its images. Core's `PreservesSup` is this property
for a map from a lattice to itself. -/
class PreservesSup' {α : Type u} {β : Type v} [CompleteLattice α] [CompleteLattice β] (f : α → β) :
    Prop where
  map_sup (s : α → Prop) :
    f (CompleteLattice.sup s) = CompleteLattice.sup (fun y => ∃ x, s x ∧ y = f x)

theorem PreservesSup'.map_iSup_le {α : Type u} {β : Type v} [CompleteLattice α] [CompleteLattice β]
    (f : α → β) [PreservesSup' f] {ι : Sort _} (X : ι → α) :
    f (iSup X) ⊑ iSup fun i => f (X i) := by
  rw [iSup, PreservesSup'.map_sup (f := f)]
  refine sup_le _ fun y ⟨x, ⟨i, hi⟩, hy⟩ => ?_
  rw [hy, ← hi]
  exact le_iSup (fun i => f (X i)) i

theorem meet_iSup_le {l : Type w} [CompleteLattice l] [Heyting l] {ι : Sort _} (x : l) (f : ι → l) :
    x ⊓ iSup f ⊑ iSup fun i => x ⊓ f i :=
  PartialOrder.rel_trans
    (meet_mono_right (iSup_le _ _ fun i =>
      le_himp_of_meet_le_left (le_iSup (fun i => x ⊓ f i) i)))
    meet_himp_le

theorem iSup_meet_ofProp_le {l : Type w} [CompleteLattice l] {ι : Sort _} {f : ι → l} {p : ι → Prop}
    {x : l} (h : ∀ i, p i → f i ⊑ x) : (iSup fun i => f i ⊓ ⌜p i⌝) ⊑ x :=
  iSup_le _ _ fun i => (CompleteLattice.meet_ofProp_le_eq_imp ..).mpr (h i)

theorem himp_mono_right_of_le {l : Type w} [CompleteLattice l] {p q q' : l} (h : q ⊑ q') :
    p ⇨ q ⊑ p ⇨ q' :=
  (PreservesSup.upperAdjoint_spec (meet p) q _).mpr fun y hy =>
    (PreservesSup.upperAdjoint_spec (meet p) q' _).mp PartialOrder.rel_refl y
      (PartialOrder.rel_trans hy h)

end Distillery
