import Demo.InstrGen

/-!
# Calls

A call pushes the return address, runs the callee, and continues when the callee returns to that
address. The return address is the end address of the call instruction in the embedding of the
program, which the abstract program cannot know. `callInstr k` therefore pushes an unknown word `v`
(`pushUnknown`) and runs the abstract callee `k (r - 8) v` with `v` as its return address. The
callee returns by throwing `v`, as every function of this development does with its parameter `ra`
(`wrp_ret`, `AddrRel`), and the caller continues if the thrown label is `v` and the stack pointer
is back at `r`. The refinement of a call instantiates `v` with the actual return address, so the
abstract state equals the concrete one, return slot included.

The call rule `wrp_call` refines the call instruction to `callInstr k`. Its precondition is the
`wrp` of the body of the callee and `k (r - 8) v` for every `v`, whose exception postcondition is
`AddrRel (r - 8) v` together with the continuation `Q` of the caller. A spec of the callee proves
this `wrp` by the rule of consequence, and its exit relation `AddrRel` is the first conjunct.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRel ofStateRepr_pred ofStateRel_pred)
open scoped Program.WP

namespace Distillery.Kraken

/-- Push an unknown 8-byte word below the stack pointer and return it. -/
def pushUnknown : BlockM MachineData Int64 :=
  ExceptT.mk fun s => do
    Demonic.assert ((Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) 8).isSome = true)
    let v ← (Demonic.unknown : Demonic Int64)
    pure (.ok v, s.push64 v)

theorem wp_pushUnknown_fun (Q : Int64 → MachineData → Prop)
    (E : (Int64 → MachineData → Prop) × EStack⟨⟩) :
    wp pushUnknown Q E = fun s => (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) 8).isSome = true ∧
      ∀ v, Q v (s.push64 v) :=
  funext fun _ => propext ⟨fun ⟨hm, h⟩ => ⟨hm, fun v => h v trivial⟩, fun ⟨hm, h⟩ => ⟨hm, fun v _ => h v⟩⟩

noncomputable def callInstr (k : BitVec 64 → Int64 → BlockM MachineData Unit) : BlockM MachineData Unit := do
  let r ← peek fun s => s.regs.get64 .rsp
  let v ← pushUnknown
  tryCatch (do k (r - 8#64) v; modifyIf (fun _ => False) id) fun l =>
    modifyIf (fun s => l = v ∧ s.regs.get64 .rsp = r) id

theorem wp_modifyIf_fun {σ : Type} (g : σ → Prop) (f : σ → σ) (Q : Unit → σ → Prop)
    (E : (Int64 → σ → Prop) × EStack⟨⟩) : wp (modifyIf g f) Q E = fun s => g s ∧ Q () (f s) :=
  funext fun s => wp_modifyIf Q E s g f

theorem wp_tryCatch_fun {σ α : Type} (x : BlockM σ α) (h : Int64 → BlockM σ α) (Q : α → σ → Prop)
    (E : (Int64 → σ → Prop) × EStack⟨⟩) : wp (tryCatch x h) Q E = wp x Q (fun l => wp (h l) Q E, E.2) :=
  funext fun s => ExceptT.wp_tryCatch x h Q E s

theorem ThrowsOnly.callInstr {P : Int64 → MachineData → Prop} (k : BitVec 64 → Int64 → BlockM MachineData Unit) :
    Distillery.Kraken.ThrowsOnly P (callInstr k) = True := eq_true fun Q E s hw => by
  simp only [Kraken.callInstr, MonadicWP.wp_bind_eq, wp_peek, wp_pushUnknown_fun, ExceptT.wp_tryCatch,
    wp_modifyIf_fun] at hw ⊢
  exact hw

theorem tryCatch_callA_bind {β : Type} (k : BitVec 64 → Int64 → BlockM MachineData Unit)
    (f : Unit → BlockM MachineData β) (h : Int64 → BlockM MachineData β) :
    tryCatch (callInstr k >>= f) h = callInstr k >>= fun u => tryCatch (f u) h := by
  apply ExceptT.ext_wp <;> intro Q E s hw <;>
    simp only [Kraken.callInstr, MonadicWP.wp_bind_eq, wp_peek, wp_pushUnknown_fun, ExceptT.wp_tryCatch,
      wp_modifyIf_fun, wp_tryCatch_fun] at hw ⊢ <;>
    exact hw

theorem abs_push64 (s : MachineData) (v : Int64) : abs (s.push64 v) = (abs s).push64 v := by
  rw [MachineData.push64_def, MachineData.push64_def]; rfl

attribute [distill_simp, kraken_sym_simp] MachineData.regs_push64 MachineData.retAddr_push64
attribute [distill_simp] Reg64s.get64_set64

section
variable [Host] [FunDecls]

@[distill] theorem wrp_call {f : Label} {g : Fragment} (hg : FunDecls.at (label f) = some g)
    (asz osz : Width) {k : BitVec 64 → Int64 → BlockM MachineData Unit}
    {Q : Unit → Unit → MachineData → Prop} {E : Int64 → Int64 → MachineData → Prop} :
    (fun s => ∀ ra, wrp (ofStateRepr abs) g.prog (k (s.regs.get64 .rsp - 8#64) ra)
      (fun _ _ _ => True)
      (fun c l t' => AddrRel (s.regs.get64 .rsp - 8#64) ra c l t' ∧ Q () () t') (s.push64 ra))
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz osz (.call (.rel (.sub (.label f) .after_current_instruction)))))
          (callInstr k) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
  obtain ⟨hk, hw⟩ := hs
  simp only [callInstr, MonadicWP.wp_bind_eq, wp_peek, wp_pushUnknown_fun, ExceptT.wp_tryCatch,
    wp_modifyIf_fun] at hw
  obtain ⟨hm, hw⟩ := hw
  refine (Program.WP.wp_call_iff hg).mpr fun [h : Embeds _] => ?_
  let ra := h.embedding.endAddr
  refine ⟨by simpa only [abs_regs, abs_dmem] using hm, ?_⟩
  rw [FunDecls.body_eq hg]
  let Qa' : Unit → MachineData → Prop := fun _ _ => False
  let Ea' : (Int64 → MachineData → Prop) × EStack⟨⟩ :=
    (fun l b => (l = ra ∧ b.regs.get64 .rsp = s.regs.get64 .rsp) ∧ Qa () b, estack⟨⟩)
  have hwk : wp (k (s.regs.get64 .rsp - 8#64) ra) Qa' Ea' (abs (s.push64 ra)) := by
    rw [abs_push64]
    refine WP.wp_mono (x := k (s.regs.get64 .rsp - 8#64) ra) ?_ ?_ _ (hw ra)
    · intro u t ht
      exact ht.1
    · refine Prod.mk_le _ _ _ ?_ PartialOrder.rel_refl
      intro l t ht
      exact ht
  have hc := wrp_transport
    (P := wrp (ofStateRepr abs) g.prog (k (s.regs.get64 .rsp - 8#64) ra) _ _)
    PartialOrder.rel_refl Qa' Ea' (s.push64 ra)
    (by
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨hk ra, hwk⟩)
  refine Program.wp_mono (fun u hu => ?_) (fun u hu => ?_) hc
  · simp only [Concretization.post_pi, ofStateRepr_pred, Qa', and_false, exists_false] at hu
  · simp only [ePosts_ret, Concretization.post_pi, ofStateRepr_pred, AddrRel_eq] at hu
    obtain ⟨l, ⟨hl, hQ⟩, ⟨hlr, -⟩, hqa⟩ := hu
    subst hl
    rw [ite_eq_left hlr]
    simp only [Concretization.post_pi, ofStateRepr_pred]
    exact ⟨(), hQ, hqa⟩

end

attribute [kraken_sym_simp_pre] tryCatch_callA_bind

end Distillery.Kraken
