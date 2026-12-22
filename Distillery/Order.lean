module

public import Std.WP

/-!
# Lattice laws

Two laws of complete Heyting lattices that the refinement laws use: `meet_iSup_le` distributes a
meet over a supremum, and `himp_mono_right_of_le` states that `p ⇨ q` grows with `q`.
-/

public section

open Lean.Order

namespace Distillery

universe w

theorem meet_iSup_le {l : Type w} [CompleteLattice l] [Heyting l] {ι : Sort _} (x : l) (f : ι → l) :
    x ⊓ iSup f ⊑ iSup fun i => x ⊓ f i :=
  PartialOrder.rel_trans
    (meet_mono_right (iSup_le _ _ fun i =>
      le_himp_of_meet_le_left (le_iSup (fun i => x ⊓ f i) i)))
    meet_himp_le

theorem himp_mono_right_of_le {l : Type w} [CompleteLattice l] {p q q' : l} (h : q ⊑ q') :
    p ⇨ q ⊑ p ⇨ q' :=
  (PreservesSup.upperAdjoint_spec (meet p) q _).mpr fun y hy =>
    (PreservesSup.upperAdjoint_spec (meet p) q' _).mp PartialOrder.rel_refl y
      (PartialOrder.rel_trans hy h)

end Distillery
