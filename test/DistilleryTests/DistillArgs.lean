import DistilleryTests.Setup.Blocks
import DistilleryTests.ForkTracer

/-!
# The arguments of `distill`

The arguments of `distill` follow core `vcgen`: a configuration, a list `[...]` with `-foo` and `*`,
a clause `simp [...]` and `with g`. The list gives a `Refinement` or `pre ⊑ wrp …` spec to the
`wrp` goals, and a `Triple` or `pre ⊑ wp …` spec to the `wp` goals.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.DistillArgs

noncomputable def setA (v : BitVec 64) : BlockM (BitVec 64) Unit := modifyIf (fun _ => True) fun _ => v

theorem wrp_setC_setA (v : BitVec 64) {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    (fun s => Q () () ⟨v, s.zf⟩) ⊑ wrp (ofStateRepr view) (setC v) (setA v) Q E :=
  (RefSpec.setC v).le_wrp

attribute [local distill high] wrp_setC_setA

/-! `-wrp_setC_setA` erases the spec `wrp_setC_setA`, and `RefSpec.setC` applies. -/

distill_def withSetA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (setC 7) ⪯[ofStateRepr view] withSetA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄

distill_def withoutSetA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (setC 7) ⪯[ofStateRepr view] withoutSetA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [-wrp_setC_setA]

example : withSetA = setA 7 := rfl
example : withoutSetA = modifyIf (fun _ => True) fun _ => 7 := rfl

/-! `*` takes the hypothesis `h` as a spec of the opaque program `body`. -/

noncomputable opaque body : BlockM CS Unit
noncomputable opaque bodyA : BlockM (BitVec 64) Unit

distill_def star (h : ∀ (Q : Unit → Unit → CS → Prop) (E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩),
    ⦃fun _ => True⦄ body ⪯[ofStateRepr view] bodyA ⦃Q; E⦄) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ body ⪯[ofStateRepr view] star ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [*]

example : star = bodyA := rfl

/-! `(stepLimit := 2)` stops the run after the steps of `RefSpec.bind` and `RefSpec.setC 7`. The
goal of `setC 8` remains. `+debug` runs the checks of core `vcgen` on every rule application. -/

section

example : ⦃fun _ => True⦄ (setC 7 >>= fun _ => setC 8) ⪯[ofStateRepr view]
    (setA 7 >>= fun _ => setA 8) ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill (stepLimit := 2)
  exact (RefSpec.setC 8).le_wrp _ trivial

example : ⦃fun _ => True⦄ (setC 7 >>= fun _ => setC 8) ⪯[ofStateRepr view]
    (setA 7 >>= fun _ => setA 8) ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill +debug
end

/-! `simp [seven]` unfolds `seven` in the verification condition `7 = seven`, which then holds. -/

def seven : BitVec 64 := 7

synth_def simpClause : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (setC 7) ⪯[ofStateRepr view] simpClause
    ⦃fun _ _ s => s.r = seven; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill simp [seven]

/-! `distill … with g` is the `grind` step `distill … <;> g`, as for `vcgen`. Both forms prove the
verification condition `7 = x` from the hypothesis `h`. -/

example (x : BitVec 64) (h : x = 7) : ⦃fun _ => True⦄ (setC 7) ⪯[ofStateRepr view] (setA 7)
    ⦃fun _ _ s => s.r = x; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill with finish

example (x : BitVec 64) (h : x = 7) : ⦃fun _ => True⦄ (setC 7) ⪯[ofStateRepr view] (setA 7)
    ⦃fun _ _ s => s.r = x; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  sym => distill <;> finish

/-! The core spec `setK_spec` in the list decomposes the `wp` goal of `setK`. -/

open ForkTracer in
def setK (v : Nat) : M Unit := fun s => pure ((), { s with locals := fun _ => some v })

open ForkTracer in
theorem setK_spec (v : Nat) (post : Unit → St → Prop) :
    ⦃fun s => post () { s with locals := fun _ => some v }⦄ setK v ⦃post⦄ := by
  refine ⟨fun s h => ?_⟩
  simp only [StateT.wp_apply_eq, StateT.run, setK, MonadicWP.wp_pure_eq]
  exact h

open ForkTracer in
@[local distill high] theorem setK_stutter {β AV : Type} (v : Nat) (k : Unit → M β)
    (a : StateT Nat Demonic AV) (Q : β → AV → St → Prop) (E : EStack⟨⟩) :
    ⦃fun s => wp (setK v) (fun u s' => s'.heap = s.heap ∧
        wrp (ofStateRepr St.heap) (k u) a Q E s') E s⦄
      (setK v >>= k) ⪯[ofStateRepr St.heap] a ⦃Q; E⦄ :=
  Refinement.stutter (R := fun u => wrp (ofStateRepr St.heap) (k u) a Q E)
    (fun X => ⟨fun s hs => by
      simp only [meet_apply, meet_prop_eq_and, Concretization.ofStateRepr_pred] at hs
      refine WP.wp_mono (x := setK v) (fun u s' h => ?_) PartialOrder.rel_refl s hs.1
      simp only [meet_apply, meet_prop_eq_and, Concretization.ofStateRepr_pred]
      exact ⟨h.2, h.1 ▸ hs.2⟩⟩)
    fun _ => ⟨PartialOrder.rel_refl⟩

open ForkTracer in
example (m : Nat) :
    ⦃(⊤ : St → Prop)⦄ (setK m >>= fun _ => getL "n") ⪯[ofStateRepr St.heap]
      (pure m : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill [setK_spec]

end Distillery.Blocks.DistillArgs
