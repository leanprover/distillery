import DistilleryTests.Setup.Blocks

/-!
# A callee spec keyed on the name of the callee fills a hole applied to bound variables

The concrete call `callC f` runs the body `body f` of the function `f`, an opaque constant. The
abstract call `callA a` reads the abstract state `w` and runs `a w`. The precondition of the rule
`RefSpec.callC` is the `wrp` of `body f` and `a v`, for every `v` with `v = t.r`, at the state
`⟨v, t.zf⟩`. The run introduces `v` as a variable, and the goal of the callee has the hole `?a v`.

The spec `inner_spec` is keyed on `body "f"`. Its parameter `w` occurs in the abstract program
`incA w` and in the precondition `t.r = w`. At the state `⟨v, t.zf⟩`, the precondition gives
`w := v`, and the hole becomes `fun v => incA v`. The premise `hf` of the spec is a verification
condition, and the hypothesis `hf` of the caller closes it. A call of the demo finds the spec of its
callee in the same way, by the name of the callee. The test guards the deviation "synthesis holes in
their context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks.CalleeSpecName

noncomputable opaque body (f : String) : BlockM CS Unit := setC 0

noncomputable def callC (f : String) : BlockM CS Unit := body f

def callA (a : BitVec 64 → BlockM (BitVec 64) Unit) : BlockM (BitVec 64) Unit := peek id >>= a

@[distill] theorem RefSpec.callC {f : String} {a : BitVec 64 → BlockM (BitVec 64) Unit}
    {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun t => ∀ v, v = t.r → wrp (ofStateRepr view) (body f) (a v) Q E ⟨v, t.zf⟩⦄
      (CalleeSpecName.callC f) ⪯[ofStateRepr view] (callA a) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, callA, MonadicWP.wp_bind_eq,
    wp_peek] at ht
  obtain ⟨h, hw⟩ := ht
  exact wrp_transport (P := wrp (ofStateRepr view) (body f) (a t.r) Q E) PartialOrder.rel_refl Qa Ea t
    (by simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]; exact ⟨h t.r rfl, hw⟩)

noncomputable def incC : BlockM CS Unit := modifyIf (fun _ => True) fun s => ⟨s.r + 1, s.zf⟩

noncomputable def incA (w : BitVec 64) : BlockM (BitVec 64) Unit := modifyIf (fun _ => True) fun _ => w + 1

@[distill] theorem inner_spec (hf : body "f" = incC) (w : BitVec 64) :
    ⦃fun t => t.r = w⦄ (body "f") ⪯[ofStateRepr view] (incA w)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  refine Refinement.intro (wrp_intro fun Qa Ea => ?_)
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, incA, wp_modifyIf, true_and] at ht
  obtain ⟨hw, ha⟩ := ht
  rw [hf]
  simp only [incC, wp_modifyIf, true_and]
  rw [Concretization.post_pi]
  exact ⟨(), trivial, by simpa only [ofStateRepr_pred, view, hw] using ha⟩

distill_def outer (hf : body "f" = incC) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (callC "f") ⪯[ofStateRepr view] outer
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  with finish

/--
info: def Distillery.Blocks.CalleeSpecName.outer : BlockM (BitVec 64) Unit :=
callA fun x => incA x
-/
#guard_msgs in
#print outer

end Distillery.Blocks.CalleeSpecName
