import Demo.Exit

/-!
# The exit catch at the top of a chain

`catchExit e b` returns where `b` throws `e`. `transport_catchExit` turns a triple about the caught
abstract program into a triple about the concrete program, whose exception postcondition at `e` is
the return postcondition of the caught program.

Here the concrete program `throw 0` refines the abstract program `throw 0` by `Spec.throw_ExceptT`
under `ofStateRepr id`. The caught program `catchExit 0 (throw 0)` returns in the initial state
(`wp_catchExit`), so the concrete program leaves through `0` in its initial state.
-/

set_option sym.debug true

open Std.WP Lean.Order Distillery Distillery.Kraken
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.CatchExitTest

abbrev M := ExceptT Nat (StateT Nat Demonic)

theorem throw_refines : ⦃fun _ => True⦄ (throw 0 : M Unit) ⪯[ofStateRepr (L := Prop) id]
    (throw 0 : M Unit) ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  ⟨Refinement.le_wrp_of_pre ⟨Distillery.Spec.throw_ExceptT 0 0⟩ fun _ _ => rfl⟩

theorem throw_caught (n : Nat) : Triple (catchExit 0 (throw 0 : M Unit)) (· = n) (fun _ t => t = n)
    (fun _ _ => False, estack⟨⟩) :=
  ⟨fun s hs => by
    rw [wp_catchExit, ExceptT.wp_throw]
    exact hs⟩

example (n : Nat) : Triple (throw 0 : M Unit) (· = n) (fun _ _ => True)
    (fun l t => l = 0 ∧ t = n, estack⟨⟩) := by
  have h := transport_catchExit throw_refines (throw_caught n)
  refine ⟨fun s hs => WP.wp_mono (x := (throw 0 : M Unit)) (fun _ _ _ => trivial) ?_ s
    (h.le_wp s (by grind))⟩
  refine Prod.mk_le _ _ _ (fun l t ht => ?_) PartialOrder.rel_refl
  simp only [Concretization.post_pi] at ht
  grind

end Distillery.CatchExitTest
