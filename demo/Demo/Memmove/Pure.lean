import Demo.Pure
import Demo.Memmove.Arrays

/-!
# What `memmove` computes, from the array program

`memmovePure` is `memmoveArrays` without state, synthesized by `distill` under
`Concretization.dropState`. The destination array becomes a value: `memmovePure n a back o` starts
from the initial destination `o` and returns the final one. Each loop of `memmovePure` has the
mutable variables `i` for the index and `o` for the array.

`memmovePure_spec` states the result of `memmovePure`: the source array `a`. `vcgen` proves it with
one invariant and one measure per loop. The backward loop keeps the cells at and above `i`, the
forward loop the cells below `i`.

`Refinement.comp_le` composes the refinements of the layers into `memmove_refines_Pure`, from the
x64 text to `memmovePure` on the source bytes. `memmove_correct` is one `Refinement.transport` of
the composition and `memmovePure_spec`, with the destination array read back as memory bytes.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred ofStateRepr_post_post)
open scoped Program.WP

set_option experimental.vcgen true

namespace Distillery.Kraken

/-! ## The program without state -/

distill_def memmovePure (n : Nat) (a : Array (BitVec 8)) (back : Bool) (o : Array (BitVec 8)) :
    Demonic (Array (BitVec 8)) from
  ⦃fun t => t ≐ o⦄ (memmoveArrays n a back) ⪯[Concretization.dropState] memmovePure
    ⦃fun _ av t => t ≐ av; estack⟨⟩⦄
  using [memmoveArrays, wrp_forIn_bind_dropState _ _ _ (_, _)]
  invariants
  · fun (c : Nat) (t : Array (BitVec 8)) (p : Nat × Array (BitVec 8)) => match p with
    | (j, arr) => c ≐ j ∧ t ≐ arr
  · fun (c : Nat) (t : Array (BitVec 8)) (p : Nat × Array (BitVec 8)) => match p with
    | (j, arr) => c ≐ j ∧ t ≐ arr
  · fun (c : Nat) (t : Array (BitVec 8)) (p : Nat × Array (BitVec 8)) => match p with
    | (j, arr) => c ≐ j ∧ t ≐ arr
  · fun (c : Nat) (t : Array (BitVec 8)) (p : Nat × Array (BitVec 8)) => match p with
    | (j, arr) => c ≐ j ∧ t ≐ arr

/--
info: def Distillery.Kraken.memmovePure : Nat → Array (BitVec 8) → Bool → Array (BitVec 8) → Demonic (Array (BitVec 8)) :=
fun n a back o =>
  if back = true then
    if n = 0 then pure o
    else do
      let mut i := n
      let mut o := o
      repeat'
        o := o.set! (i - 1) a[i - 1]!
        if ¬i - 1 = 0 then 
          i := i - 1
        else
          break
      pure o
  else
    if n = 0 then pure o
    else do
      let mut i := 0
      let mut o := o
      repeat'
        o := o.set! i a[i]!
        if ¬n = i + 1 then 
          i := i + 1
        else
          break
      pure o
-/
#guard_msgs in
#print memmovePure

theorem memmovePure_spec {n : Nat} {a o : Array (BitVec 8)} {back : Bool} (ha : a.size = n)
    (ho : o.size = n) :
    ⦃True⦄ memmovePure n a back o ⦃fun r => r = a⦄ := by
  vcgen [memmovePure]
    invariants
    · WhileInvariant.mk fun (done : Bool) (p : Nat × Array (BitVec 8)) =>
        (done = true → p.2 = a) ∧
          (done = false → 0 < p.1 ∧ p.1 ≤ n ∧ p.2.size = n ∧ ∀ j, p.1 ≤ j → j < n → p.2[j]! = a[j]!)
    · Variant.ofMeasure fun (p : Nat × Array (BitVec 8)) => p.1
    · WhileInvariant.mk fun (done : Bool) (p : Nat × Array (BitVec 8)) =>
        (done = true → p.2 = a) ∧
          (done = false → p.1 < n ∧ p.2.size = n ∧ ∀ j < p.1, p.2[j]! = a[j]!)
    · Variant.ofMeasure fun (p : Nat × Array (BitVec 8)) => n - p.1
    simp [Variant.evalsBelow_ofMeasure_nat]
    with finish

/-! ## The chain of refinements -/

/-- The memory at the entry of `memmove`: the source `S` and the destination `O` of `n` mapped
bytes, apart from each other, and both apart from the return slot at `rsp`. -/
structure MoveBytes (m : DataMem) (S O rsp : BitVec 64) (n : Nat) : Prop where
  len : n < 2 ^ 61
  mapS : Mem.Mapped [(S, 1 * n)] m
  mapO : Mem.Mapped [(O, 1 * n)] m
  disj : Mem.Blocks.Disjoint [(O, 1 * n)] [(S, 1 * n)]
  apart : MoveApart (Fr rsp 0 0) S O n

attribute [grind →] MoveBytes.apart MoveBytes.len

@[grind →] theorem MoveBytes.layout {m : DataMem} {S O rsp : BitVec 64} {n : Nat}
    (h : MoveBytes m S O rsp n) :
    ArrayLayout 1 8 [(S, (words 1 8 m S n).toArray)] O n (FState.split (Fr rsp 0 0) m).dmem where
  width := by omega
  bits := rfl
  len := h.len
  mapped := Mapped.split h.mapO h.apart.2
  inputs := ⟨InputAt.split (show InputAt 1 8 m O n S (words 1 8 m S n).toArray by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [size_words_toArray] <;> first | exact h.len | exact h.mapS | exact h.disj)
    (by omega) (by rw [size_words_toArray]; exact h.apart.1), trivial⟩

section
variable (r₀ : BitVec 64) (ra : Int64)

theorem memmoveRegs₀_refines_Arrays {O S : BitVec 64} {n : Nat} {a : Array (BitVec 8)} {back : Bool} :
    ⦃fun m => (r₀ ≐ₛ r₀ ∧ retAddrAt m r₀ = some ra) ∧
      (CondCode.nc.cmp O S ≐ back ∧ S ≐ₐ a ∧ a.size = n ∧
        ArrayLayout 1 8 [(S, a)] O n (FState.split (Fr r₀ 0 0) m).dmem ∧ MoveApart (Fr r₀ 0 0) S O n)⦄
      (memmoveRegs₀ O S (BitVec.ofNat 64 n) r₀ r₀ ra)
      ⪯[(ofStateRepr (FState.split (Fr r₀ 0 0))).comp (ofStateRepr fun s : FState => outView 1 8 O n s.dmem)]
      (memmoveArrays n a back)
      ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (memmoveArrays.refines O S r₀ n a back)
    ⟨(memmoveFrame.refines O S (BitVec.ofNat 64 n) r₀ r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

theorem memmoveLoops_refines_Arrays {O S : BitVec 64} {n : Nat} {a : Array (BitVec 8)} {back : Bool} :
    ⦃fun t => RegsRel [(.rdi, O), (.rsi, S), (.rdx, BitVec.ofNat 64 n), (.rsp, r₀)] t ∧
      ((r₀ ≐ₛ r₀ ∧ retAddrAt t.dmem r₀ = some ra) ∧
        (CondCode.nc.cmp O S ≐ back ∧ S ≐ₐ a ∧ a.size = n ∧
          ArrayLayout 1 8 [(S, a)] O n (FState.split (Fr r₀ 0 0) t.dmem).dmem ∧ MoveApart (Fr r₀ 0 0) S O n))⦄
      (memmoveLoops r₀ ra)
      ⪯[(ofStateRepr MachineData.dmem).comp ((ofStateRepr (FState.split (Fr r₀ 0 0))).comp
        (ofStateRepr fun s : FState => outView 1 8 O n s.dmem))]
      (memmoveArrays n a back)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rax = O ∧ t.regs.get64 .rsp = r₀ + 8 ∧
        v = (), estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (memmoveRegs₀_refines_Arrays r₀ ra)
    ⟨(memmoveRegs₀.synth_spec O S (BitVec.ofNat 64 n) r₀ r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

theorem memmoveLoops_refines_Pure {O S : BitVec 64} {n : Nat} {a o : Array (BitVec 8)} {back : Bool} :
    ⦃fun t => RegsRel [(.rdi, O), (.rsi, S), (.rdx, BitVec.ofNat 64 n), (.rsp, r₀)] t ∧
      ((r₀ ≐ₛ r₀ ∧ retAddrAt t.dmem r₀ = some ra) ∧
        (CondCode.nc.cmp O S ≐ back ∧ S ≐ₐ a ∧ a.size = n ∧
          ArrayLayout 1 8 [(S, a)] O n (FState.split (Fr r₀ 0 0) t.dmem).dmem ∧
          MoveApart (Fr r₀ 0 0) S O n)) ∧
      outView 1 8 O n (FState.split (Fr r₀ 0 0) t.dmem).dmem = o⦄
      (memmoveLoops r₀ ra) ⪯[memToArray 1 8 r₀ O 0 n] (memmovePure n a back o)
      ⦃fun _ _ _ => True; (fun l av t => l = ra ∧ t.regs.get64 .rax = O ∧ t.regs.get64 .rsp = r₀ + 8 ∧
        outView 1 8 O n (FState.split (Fr r₀ 0 0) t.dmem).dmem = av, estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (memmovePure.synth_spec n a back o)
    ⟨(memmoveLoops_refines_Arrays r₀ ra).le_wrp_of_pre fun _ h => ⟨h.1, h.2.1⟩⟩

end

section
variable [Host] [FunDecls] [Embeds memmove] (s : MachineData) (ra : Int64)

theorem memmove_refines_Pure {O S : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = O) (hrsi : (s.push64 ra).regs.get64 .rsi = S)
    (hrdx : (s.push64 ra).regs.get64 .rdx = BitVec.ofNat 64 n)
    (hmem : MoveBytes (s.push64 ra).dmem S O ((s.push64 ra).regs.get64 .rsp) n) :
    ⦃(· = s.push64 ra)⦄ memmove
      ⪯[machineToArray 1 8 ((s.push64 ra).regs.get64 .rsp) O 0 n]
      (memmovePure n (words 1 8 (s.push64 ra).dmem S n).toArray (CondCode.nc.cmp O S)
        (words 1 8 (s.push64 ra).dmem O n).toArray)
      ⦃fun _ _ _ => True; fun a av t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp ∧
        t.regs.get64 .rax = O ∧
        outView 1 8 O n (FState.split (Fr ((s.push64 ra).regs.get64 .rsp) 0 0) t.dmem).dmem = av⦄ := by
  have hr : retAddrAt (s.push64 ra).dmem ((s.push64 ra).regs.get64 .rsp) = some ra := by
    have h := MachineData.retAddr_push64 s ra
    rw [MachineData.retAddr_eq] at h
    exact h
  exact Refinement.comp_le (by grind) (by grind) (by grind)
    (memmoveLoops_refines_Pure ((s.push64 ra).regs.get64 .rsp) ra (S := S) (back := CondCode.nc.cmp O S))
    ⟨(memmoveLoops.refines ((s.push64 ra).regs.get64 .rsp) ra).le_wrp_of_pre fun t ht => by
      subst ht; exact ⟨rfl, MachineData.retAddr_push64 s ra⟩⟩

/-- What the x64 text of `memmove` computes on disjoint regions: started at `s.push64 ra` with
`rdi` pointing to the destination, `rsi` to the source and `rdx` holding the length `n`, it returns
to `ra` with the stack pointer of the caller and `rax` holding the destination, and the destination
holds the bytes of the source. -/
theorem memmove_correct {O S : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = O) (hrsi : (s.push64 ra).regs.get64 .rsi = S)
    (hrdx : (s.push64 ra).regs.get64 .rdx = BitVec.ofNat 64 n)
    (hmem : MoveBytes (s.push64 ra).dmem S O ((s.push64 ra).regs.get64 .rsp) n) :
    Triple memmove (fun t => t = s.push64 ra) (fun _ _ => True)
      (fun a t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp ∧ t.regs.get64 .rax = O
        ∧ words 1 8 t.dmem O n = words 1 8 (s.push64 ra).dmem S n) := by
  have h := (memmove_refines_Pure s ra hrdi hrsi hrdx hmem).transport
    (memmovePure_spec (size_words_toArray _ _ _) (size_words_toArray _ _ _))
  refine ⟨fun t ht => WP.wp_mono (x := memmove) (fun _ _ _ => trivial) ?_ t (h.le_wp t (by grind))⟩
  intro a t hE
  have hO := hmem.apart.2
  have hn := hmem.len
  grind [outView_split]

end

end Distillery.Kraken
