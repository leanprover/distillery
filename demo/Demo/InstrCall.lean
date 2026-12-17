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

The call rule `wrp_call` refines the call of the function `f` to `callInstr k`, as kraken's
`call_label` does for `wp`. Its precondition has two parts. The first part is the `wrp` of
`FunDecls.body f` and `k sp v`, for the stack pointer `sp = r - 8` of the callee and every `v`, at
the state `s.pushAt sp v`, which equals `s.push64 v`, with the exception postcondition
`AddrRel sp v`. The second part is the continuation `Q` of the caller at every state. The spec of the
callee is keyed on `FunDecls.body f`, so the call site finds it by the name of the callee. For the
callee `swapInstr` with the spec `⦃rsp = r₀ ∧ retAddr = some ra⦄ FunDecls.body "_swap" ⪯
swapInstr r₀ ra`, the run introduces `sp` and `v` as variables, and the precondition of the spec at
`s.pushAt sp v` gives `r₀ := sp` and `ra := v`. So the hole `?k sp v` becomes `swapInstr sp v`. The
continuation is a separate goal in the context of the call, next to the goal of the callee.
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

/-- Push the 8-byte word `v` at the stack pointer `sp`. -/
def MachineData.pushAt (s : MachineData) (sp : BitVec 64) (v : Int64) : MachineData :=
  { s with regs := s.regs.set64 .rsp sp, dmem := Mem.storeInt s.dmem sp 8 v.toBitVec.toInt }

theorem MachineData.push64_eq_pushAt (s : MachineData) (v : Int64) :
    s.push64 v = s.pushAt (s.regs.get64 .rsp - 8#64) v := rfl

@[distill_simp] theorem MachineData.regs_pushAt (s : MachineData) (sp : BitVec 64) (v : Int64) :
    (s.pushAt sp v).regs = s.regs.set64 .rsp sp := rfl

@[distill_simp] theorem MachineData.dmem_pushAt (s : MachineData) (sp : BitVec 64) (v : Int64) :
    (s.pushAt sp v).dmem = Mem.storeInt s.dmem sp 8 v.toBitVec.toInt := rfl

@[distill_simp] theorem MachineData.retAddr_pushAt (s : MachineData) (sp : BitVec 64) (v : Int64) :
    (s.pushAt sp v).retAddr = some v := by
  rw [MachineData.retAddr_eq, regs_pushAt, dmem_pushAt]
  simp only [Reg64s.get64_set64, ite_true, Mem.loadInt_storeInt_64, Option.map_some,
    Int64.ofBitVec_ofBytes_toBytes]

section
variable [Host] [FunDecls]

@[distill] theorem wrp_call {f : Label} (asz osz : Width) {k : BitVec 64 → Int64 → BlockM MachineData Unit}
    {Q : Unit → Unit → MachineData → Prop} {E : Int64 → Int64 → MachineData → Prop} :
    (fun s => (∀ sp, sp = s.regs.get64 .rsp - 8#64 → ∀ ra,
      wrp (ofStateRepr abs) (FunDecls.body f) (k sp ra) (fun _ _ _ => True) (AddrRel sp ra)
        (s.pushAt sp ra)) ∧ ∀ t, Q () () t)
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz osz (.call (.rel (.sub (.label f) .after_current_instruction)))))
          (callInstr k) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
  obtain ⟨⟨hk, hQ⟩, hw⟩ := hs
  simp only [callInstr, MonadicWP.wp_bind_eq, wp_peek, wp_pushUnknown_fun, ExceptT.wp_tryCatch,
    wp_modifyIf_fun] at hw
  obtain ⟨hm, hw⟩ := hw
  let Qa' : Unit → MachineData → Prop := fun _ _ => False
  have hc : ∀ ra, WP.wp (FunDecls.body f) (fun _ _ => False)
      (fun l t => ∃ l', l = l' ∧ (l' = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp) ∧
        Qa () (abs t)) (s.push64 ra) := by
    intro ra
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
      (P := wrp (ofStateRepr abs) (FunDecls.body f) (k (s.regs.get64 .rsp - 8#64) ra) _ _)
      PartialOrder.rel_refl Qa' Ea' (s.push64 ra)
      (by
        simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
        exact ⟨hk _ rfl ra, hwk⟩)
    refine Program.wp_mono (fun u hu => ?_) (fun u hu => ?_) hc
    · simp only [Concretization.post_pi, ofStateRepr_pred, Qa', and_false, exists_false] at hu
    · simp only [ePosts_ret, Concretization.post_pi, ofStateRepr_pred, AddrRel_eq] at hu
      obtain ⟨l, hl, hlr, hqa⟩ := hu
      exact ⟨l, hl, ⟨hlr.1, hlr.2⟩, hqa⟩
  cases hg : FunDecls.at (label f) with
  | none =>
    have h0 := hc 0
    simp only [FunDecls.body, hg, Option.map_none, Option.getD_none] at h0
    exact (Program.wp_nil_elim h0 ⟨0, List.nil_prefix⟩).elim
  | some g =>
    refine (Program.WP.wp_call_iff hg).mpr fun [h : Embeds _] => ?_
    let ra := h.embedding.endAddr
    refine ⟨by simpa only [abs_regs, abs_dmem] using hm, ?_⟩
    refine Program.wp_mono (fun u hu => hu) (fun u hu => ?_) (hc ra)
    obtain ⟨l, hl, ⟨hlr, -⟩, hqa⟩ := hu
    subst hl
    rw [ite_eq_left hlr]
    simp only [Concretization.post_pi, ofStateRepr_pred]
    exact ⟨(), hQ u.data, hqa⟩

end

attribute [kraken_sym_simp_pre] tryCatch_callA_bind

/-! The callee spec `swapInstr.synth_spec` has the premise `FunDecls.at (label "_swap") = some
⟨swap⟩`, and every call site of `_swap` gets a verification condition for it. The caller has that
premise as the hypothesis `hs`. The grind step `call_finish hs` closes a verification condition by
`hs` at reducible transparency, and runs `finish` on the others. -/

macro "call_finish " h:term:max : grind =>
  `(grind| first (tactic => with_reducible exact $h) (finish))

end Distillery.Kraken
