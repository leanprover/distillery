import Demo.RegsCall
import Demo.Frame

/-!
# Calls with the frame split off

`callFrame bs p k` is the call over the split state, for the return slot `p`, a region and an
address. It pushes an unknown word `v` into the slot (`pushUnknownFrame`) and runs the abstract
callee `k v` in `StateT FState Demonic`, whose return is the return of the call. The call rule
`RefSpec.callRegs_callFrame` refines `callRegs r kL` to `callFrame bs p kF`. Its precondition
is the `wrp` of `kL v` and `kF v` for every `v`, whose return relation is the continuation `Q` of
the caller, for every state with the frame of the caller after the push. The spec of the callee
fills the hole `?kF v`. The premise `KeepsFrame (kF v)` states that the callee leaves the frame of
the caller unchanged. By `retAddrAt_eq_of_restrict_eq`, two memories that agree on a frame hold the
same return address in that frame.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Kraken

theorem retAddrAt_eq_of_restrict_eq {bs : List (BitVec 64 × Nat)} {m m' : DataMem} {p : BitVec 64}
    (h : m'.restrict bs = m.restrict bs) (hi : Mem.Blocks.Inside p 8 bs) :
    retAddrAt m' p = retAddrAt m p := by
  rw [retAddrAt_eq, retAddrAt_eq, ← Mem.loadInt_restrict_of_inside hi, h,
    Mem.loadInt_restrict_of_inside hi]

grind_pattern retAddrAt_eq_of_restrict_eq => retAddrAt m' p, Mem.restrict m' bs, Mem.restrict m bs

/-- `x` leaves the frame of the state unchanged. -/
def KeepsFrame {α : Type} (x : StateT FState Demonic α) : Prop :=
  ∀ (Q : α → FState → Prop) (E : EStack⟨⟩) s, wp x Q E s →
    wp x (fun a s' => Q a s' ∧ s'.frame = s.frame) E s

section
variable {α β : Type}

theorem KeepsFrame.pure (a : α) : KeepsFrame (pure a : StateT FState Demonic α) = True :=
    eq_true fun Q E s hw => by
  rw [MonadicWP.wp_pure_eq] at hw ⊢
  exact ⟨hw, rfl⟩

theorem KeepsFrame.bind {x : StateT FState Demonic α} {k : α → StateT FState Demonic β}
    (hx : KeepsFrame x) (hk : ∀ a, KeepsFrame (k a)) : KeepsFrame (x >>= k) = True :=
    eq_true fun Q E s hw => by
  rw [MonadicWP.wp_bind_eq] at hw ⊢
  refine WP.wp_mono (x := x) (fun a t ⟨ht, hf⟩ => ?_) PartialOrder.rel_refl s (hx _ _ s hw)
  exact WP.wp_mono (x := k a) (fun b u ⟨hu, hf'⟩ => ⟨hu, hf'.trans hf⟩) PartialOrder.rel_refl t
    (hk a _ _ t ht)

theorem KeepsFrame.zoom_dmem (x : StateT DataMem Demonic α) : KeepsFrame (St.zoom .dmem x) = True :=
    eq_true fun Q E s hw => by
  rw [St.wp_zoom] at hw ⊢
  exact WP.wp_mono (x := x) (fun a m h => ⟨h, rfl⟩) PartialOrder.rel_refl _ hw

theorem KeepsFrame.assert_bind (g : FState → Prop) {x : StateT FState Demonic α} (hx : KeepsFrame x) :
    KeepsFrame (StateT.assert g >>= fun _ => x) = True := eq_true fun Q E s hw => by
  rw [St.wp_assert_bind] at hw ⊢
  exact ⟨hw.1, hx _ _ s hw.2⟩

theorem KeepsFrame.loadIn_dmem (bs : List (BitVec 64 × Nat)) (n : Nat) (a : BitVec 64) :
    KeepsFrame (St.loadIn bs .dmem n a) = True := by
  unfold St.loadIn
  exact KeepsFrame.assert_bind _ (of_eq_true (KeepsFrame.zoom_dmem _))

theorem KeepsFrame.storeIn_dmem (bs : List (BitVec 64 × Nat)) (n : Nat) (a v : BitVec 64) :
    KeepsFrame (St.storeIn bs .dmem n a v) = True := by
  unfold St.storeIn
  exact KeepsFrame.assert_bind _ (of_eq_true (KeepsFrame.zoom_dmem _))

end

/-- Push an unknown 8-byte word into the slot `p` and return it. -/
def pushUnknownFrame (bs : List (BitVec 64 × Nat)) (p : Region × BitVec 64) :
    StateT FState Demonic Int64 := fun s => do
  Demonic.assert (DmemOk bs p.2 8 p.1 ∧ (Mem.loadInt (s.get p.1) p.2 8).isSome = true)
  let v : Int64 ← Demonic.unknown
  pure (v, s.set p.1 ((s.get p.1).storeInt p.2 8 (Int64.toBitVec v).toInt))

theorem wp_pushUnknownFrame_fun (bs : List (BitVec 64 × Nat)) (p : Region × BitVec 64)
    (Q : Int64 → FState → Prop) (E : EStack⟨⟩) :
    wp (pushUnknownFrame bs p) Q E = fun s =>
      (DmemOk bs p.2 8 p.1 ∧ (Mem.loadInt (s.get p.1) p.2 8).isSome = true) ∧
      ∀ v, Q v (s.set p.1 ((s.get p.1).storeInt p.2 8 (Int64.toBitVec v).toInt)) := by
  funext s
  simp only [StateT.wp_apply_eq, StateT.run, pushUnknownFrame, MonadicWP.wp_bind_eq, Demonic.wp_assert_eq,
    Demonic.wp_unknown_eq, MonadicWP.wp_pure_eq]

noncomputable def callFrame (bs : List (BitVec 64 × Nat)) (p : Region × BitVec 64)
    (k : Int64 → StateT FState Demonic Unit) : StateT FState Demonic Unit :=
  pushUnknownFrame bs p >>= k

section
variable {Q : Unit → Unit → DataMem → Prop} {E : EStack⟨⟩}

theorem RefSpec.callRegs_callFrame {bs : List (BitVec 64 × Nat)} {kL : Int64 → StateT DataMem Demonic Unit}
    {kF : Int64 → StateT FState Demonic Unit} (r : BitVec 64) (reg : Region) (x : BitVec 64) (P : Prop)
    (hkeep : ∀ v, KeepsFrame (kF v)) :
    ⦃fun m => PureRefinement (r - 8#64) (reg, x) P (Located bs 8) ∧ P ∧
      (DmemOk bs (r - 8#64) 8 reg →
        ∀ v : Int64, wrp (ofStateRepr (FState.split bs)) (kL v) (kF v)
          (fun _ u m' => m'.restrict bs = (m.storeInt (r - 8#64) 8 v.toBitVec.toInt).restrict bs → Q () u m')
          estack⟨⟩ (m.storeInt (r - 8#64) 8 v.toBitVec.toInt))⦄
      (callRegs r kL) ⪯[ofStateRepr (FState.split bs)] (callFrame bs (reg, x) kF) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro m hm
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hm
  obtain ⟨⟨hl, hP, hk⟩, hw⟩ := hm
  obtain ⟨hrx, hf⟩ := hl hP
  subst hrx
  simp only [callFrame, MonadicWP.wp_bind_eq, wp_pushUnknownFrame_fun] at hw
  obtain ⟨⟨hd, hm⟩, hw⟩ := hw
  have hr := InRegion.of_ok hf hd
  have hk := hk hd
  rw [hr.loadInt] at hm
  simp only [callRegs, MonadicWP.wp_bind_eq, wp_pushUnknownRegs_fun]
  refine ⟨hm, fun v => ?_⟩
  have hsplit := hr.split_storeInt (m := m) v.toBitVec.toInt
  have hwS := hw v
  rw [← hsplit] at hwS
  have hkp := hkeep v _ _ _ hwS
  have hc := wrp_transport (P := wrp (ofStateRepr (FState.split bs)) (kL v) (kF v) _ _)
    PartialOrder.rel_refl _ Ea (m.storeInt (r - 8#64) 8 v.toBitVec.toInt)
    (by simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]; exact ⟨hk v, hkp⟩)
  refine WP.wp_mono (x := kL v) ?_ PartialOrder.rel_refl _ hc
  intro u m' hu
  simp only [Concretization.post_pi, ofStateRepr_pred] at hu ⊢
  obtain ⟨av, hQ, hqa, hfr⟩ := hu
  exact ⟨av, hQ hfr, hqa⟩

end

theorem RefSpec.pushUnknownFrame_frame {σa : Type} {view : DataMem → σa} {Q : Int64 → Unit → FState → Prop}
    {E : EStack⟨⟩} (bs : List (BitVec 64 × Nat)) (x : BitVec 64) :
    ⦃(fun s => (Mem.loadInt s.frame x 8).isSome = true ∧
      ∀ v : Int64, Q v () (s.set .frame (Mem.storeInt s.frame x 8 (Int64.toBitVec v).toInt)))⦄
      (pushUnknownFrame bs (.frame, x)) ⪯[ofStateRepr fun s : FState => view s.dmem]
          (pure () : StateT σa Demonic Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_pure_eq] at hs
  obtain ⟨⟨hm, hq⟩, hqa⟩ := hs
  rw [wp_pushUnknownFrame_fun]
  refine ⟨⟨trivial, hm⟩, fun v => ?_⟩
  rw [Concretization.post_pi]
  exact ⟨(), hq v, hqa⟩

attribute [distill] RefSpec.pushUnknownFrame_frame

end Distillery.Kraken
