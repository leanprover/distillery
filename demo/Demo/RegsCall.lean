import Demo.InstrCall
import Demo.Regs

/-!
# Calls with their registers lifted

`callRegs r k` is the call over the data memory alone, for the stack pointer `r` of the caller.
It pushes an unknown word `v` below `r` (`pushUnknownRegs`) and runs the abstract callee `k v` in
`StateT DataMem Demonic`, whose return is the return of the call. The call rule
`RefSpec.callA_callL` refines `callInstr kT` to `callRegs r kL`. Its precondition is the `wrp` of
`kT (r - 8) v` and `kL v` for every `v`, whose exit relation relates the exit at `v` with the stack
pointer `r` to the return of `kL v`, and whose return relation is `False`: the concrete callee
leaves only through its exit. The spec of the callee, a `distill_def`, fills the hole `?kL v`. Its
precondition names the registers that the callee reads, and its exit relation names the registers
that the return keeps. The caller continues with that exit relation alone, so the registers that the
callee clobbers have no value.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Kraken

/-- Push an unknown 8-byte word below the stack pointer `r` and return it. -/
def pushUnknownRegs (r : BitVec 64) : StateT DataMem Demonic Int64 := fun m => do
  Demonic.assert ((Mem.loadInt m (r - 8#64) 8).isSome = true)
  let v ← (Demonic.unknown : Demonic Int64)
  pure (v, m.storeInt (r - 8#64) 8 v.toBitVec.toInt)

theorem wp_pushUnknownRegs_fun (r : BitVec 64) (Q : Int64 → DataMem → Prop) (E : EStack⟨⟩) :
    wp (pushUnknownRegs r) Q E = fun m => (Mem.loadInt m (r - 8#64) 8).isSome = true ∧
      ∀ v, Q v (m.storeInt (r - 8#64) 8 v.toBitVec.toInt) := by
  funext m
  simp only [StateT.wp_apply_eq, StateT.run, pushUnknownRegs, MonadicWP.wp_bind_eq, Demonic.wp_assert_eq,
    Demonic.wp_unknown_eq, MonadicWP.wp_pure_eq]

noncomputable def callRegs (r : BitVec 64) (k : Int64 → StateT DataMem Demonic Unit) :
    StateT DataMem Demonic Unit :=
  pushUnknownRegs r >>= k

section
variable {Q : Unit → Unit → MachineData → Prop} {E : (Int64 → Unit → MachineData → Prop) × EStack⟨⟩}

theorem RefSpec.callA_callL {kT : BitVec 64 → Int64 → BlockM MachineData Unit}
    {kL : Int64 → StateT DataMem Demonic Unit} {r : BitVec 64} :
    ⦃fun t => t.regs.get64 .rsp ≐ r ∧
      ∀ v, wrp (ofStateRepr MachineData.dmem) (kT (r - 8#64) v) (kL v) (fun _ _ _ => False)
        (fun c u t' => c = v ∧ t'.regs.get64 .rsp = r ∧ (t'.regs.get64 .rsp ≐ r → Q () u t'),
          estack⟨⟩) (t.push64 v)⦄
      (callInstr kT) ⪯[ofStateRepr MachineData.dmem] (callRegs r kL) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at ht
  obtain ⟨⟨hr, hk⟩, hw⟩ := ht
  have hr : t.regs.get64 .rsp = r := hr trivial
  simp only [callRegs, MonadicWP.wp_bind_eq, wp_pushUnknownRegs_fun] at hw
  obtain ⟨hm, hw⟩ := hw
  simp only [callInstr, MonadicWP.wp_bind_eq, wp_peek, wp_pushUnknown_fun, wp_tryCatch_ExceptT_eq,
    wp_modifyIf_fun]
  rw [hr]
  refine ⟨hm, fun v => ?_⟩
  have hdm : (t.push64 v).dmem = t.dmem.storeInt (r - 8#64) 8 v.toBitVec.toInt := by
    simp only [MachineData.dmem_push64, hr]
  have hc := wrp_transport (P := wrp (ofStateRepr MachineData.dmem) (kT (r - 8#64) v) (kL v) _ _)
    PartialOrder.rel_refl Qa Ea (t.push64 v)
    (by
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨hk v, hdm ▸ hw v⟩)
  refine WP.wp_mono (x := kT (r - 8#64) v) ?_ ?_ _ hc
  · intro u t' ht'
    simp only [Concretization.post_pi, false_and, exists_false] at ht'
  · refine Prod.mk_le _ _ _ ?_ PartialOrder.rel_refl
    intro c t' ht'
    simp only [Concretization.post_pi, ofStateRepr_pred] at ht'
    obtain ⟨u, ⟨hcv, hrs, hQ⟩, hqa⟩ := ht'
    refine ⟨⟨hcv, hrs⟩, ?_⟩
    rw [Concretization.post_pi]
    exact ⟨u, hQ (PureRefinement.of_rel hrs), hqa⟩

end

end Distillery.Kraken
