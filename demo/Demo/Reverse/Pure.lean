import Demo.Pure
import Demo.Reverse.Arrays

/-!
# What `reverse_` computes, from the array program

`reversePure` is `reverseArrays` without state, synthesized by `distill` with
`wrp_forIn_bind_dropState`: the array becomes the second variable `o` of the loop.
`reversePure_spec` states, by `vcgen`, that `reversePure n a` returns `a.reverse`. The invariant
states that the cells below `i` and above `n - 1 - i` hold the reversed values, and that the cells
between hold the input. The measure is `n - 1 - 2 * i`.

`Refinement.comp_le` composes the refinements of the layers into `reverse_refines_Pure`, from the
x64 text to `reversePure` on the input array. `reverse_correct` is one `Refinement.transport` of the
composition and `reversePure_spec`, with the output array read back as memory words.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred ofStateRepr_post_post)
open scoped Program.WP

set_option experimental.vcgen true

namespace Distillery.Kraken

/-! ## The program without state -/

distill_def reversePure (n : Nat) (o : Array (BitVec 64)) : Demonic (Array (BitVec 64)) from
  ⦃fun t => t ≐ o⦄ (reverseArrays n) ⪯[Concretization.dropState] reversePure
    ⦃fun _ av t => t ≐ av; estack⟨⟩⦄
  using [reverseArrays, wrp_forIn_bind_dropState _ _ _ (_, _)]
  invariants
  · fun (c : Nat) (t : Array (BitVec 64)) (p : Nat × Array (BitVec 64)) => match p with
    | (i, arr) => c ≐ i ∧ t ≐ arr
  · fun (c : Nat) (t : Array (BitVec 64)) (p : Nat × Array (BitVec 64)) => match p with
    | (i, arr) => c ≐ i ∧ t ≐ arr

/--
info: def Distillery.Kraken.reversePure : Nat → Array (BitVec 64) → Demonic (Array (BitVec 64)) :=
fun n o =>
  if n.blt 2 = true then pure o
  else do
    let mut i := 0
    let mut o := o
    repeat'
      o := (o.set! i o[n - 1 - i]!).set! (n - 1 - i) o[i]!
      if (i + 1).blt (n - 1 - i - 1) = true then 
        i := i + 1
      else
        break
    pure o
-/
#guard_msgs in
#print reversePure

theorem reversePure_spec {n : Nat} {a : Array (BitVec 64)} (ha : a.size = n) :
    ⦃True⦄ reversePure n a ⦃fun r => r = a.reverse⦄ := by
  vcgen [reversePure]
    invariants
    · WhileInvariant.mk fun (done : Bool) (p : Nat × Array (BitVec 64)) =>
        (done = true → p.2 = a.reverse) ∧
          (done = false → p.2.size = n ∧ p.1 < n - 1 - p.1 ∧
            (∀ k, k < p.1 → p.2[k]! = a[n - 1 - k]!) ∧
            (∀ k, n - 1 - p.1 < k → k < n → p.2[k]! = a[n - 1 - k]!) ∧
            (∀ k, p.1 ≤ k → k ≤ n - 1 - p.1 → p.2[k]! = a[k]!))
    · Variant.ofMeasure fun (p : Nat × Array (BitVec 64)) => n - 1 - 2 * p.1
    simp [Variant.evalsBelow_ofMeasure_nat]
    with finish

/-! ## The chain of refinements -/

/-- The memory at the entry of `reverse_`: an array `A` of `n` mapped words apart from the frame of
six words and the return slot at `rsp`, and the frame mapped. -/
structure ReverseArray (m : DataMem) (A rsp : BitVec 64) (n : Nat) : Prop where
  len : n < 2 ^ 61
  mapA : Mem.Mapped [(A, 8 * n)] m
  apart : Mem.Blocks.Disjoint [(A, 8 * n)] (Fr rsp 6 0)
  frame : Mem.Mapped (Fr rsp 6 0) m

attribute [grind →] ReverseArray.len ReverseArray.apart

@[grind →] theorem ReverseArray.layout {m : DataMem} {A rsp : BitVec 64} {n : Nat} (h : ReverseArray m A rsp n) :
    ArrayLayout 8 64 [] A n (FState.split (Fr rsp 6 0) m).dmem where
  width := by omega
  bits := rfl
  len := h.len
  mapped := Mapped.split h.mapA h.apart
  inputs := trivial

@[grind →] theorem ReverseArray.frame_split {m : DataMem} {A rsp : BitVec 64} {n : Nat} (h : ReverseArray m A rsp n) :
    Mem.Mapped (Fr rsp 6 0) (FState.split (Fr rsp 6 0) m).frame :=
  Mapped.split_frame h.frame

section
variable [Host] [FunDecls] [Embeds swap] (rsp : BitVec 64) (ra : Int64)

theorem reverseRegs_refines_Arrays {rdi rax rbx r12 r14 r15 : BitVec 64} {n : Nat} :
    ⦃fun m => (rsp ≐ₛ rsp ∧ retAddrAt m rsp = some ra) ∧
      (BitVec.ofNat 64 n ≐ₙ n ∧ ArrayLayout 8 64 [] rdi n (FState.split (Fr rsp 6 0) m).dmem ∧
        Mem.Blocks.Disjoint [(rdi, 8 * n)] (Fr rsp 6 0) ∧ Mem.Mapped (Fr rsp 6 0) (FState.split (Fr rsp 6 0) m).frame)⦄
      (reverseRegs rdi (BitVec.ofNat 64 n) rax rbx r12 r14 r15 rsp ra)
      ⪯[(ofStateRepr (FState.split (Fr rsp 6 0))).comp (ofStateRepr fun s : FState => outView 8 64 rdi n s.dmem)]
      (reverseArrays n)
      ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind)
    (reverseArrays.refines rdi (BitVec.ofNat 64 n) rax rbx r12 r14 r15 rsp n)
    ⟨(reverseFrame.refines rdi (BitVec.ofNat 64 n) rax rbx r12 r14 r15 rsp ra).le_wrp_of_pre fun _ h => h.1⟩

theorem reverseLoops_refines_Arrays {rdi rax rbx rbp r12 r13 r14 r15 : BitVec 64} {n : Nat} :
    ⦃fun t => RegsRel [(.rdi, rdi), (.rsi, BitVec.ofNat 64 n), (.rax, rax), (.rsp, rsp), (.rbx, rbx), (.rbp, rbp),
        (.r12, r12), (.r13, r13), (.r14, r14), (.r15, r15)] t ∧
      ((rsp ≐ₛ rsp ∧ retAddrAt t.dmem rsp = some ra) ∧
        (BitVec.ofNat 64 n ≐ₙ n ∧ ArrayLayout 8 64 [] rdi n (FState.split (Fr rsp 6 0) t.dmem).dmem ∧
          Mem.Blocks.Disjoint [(rdi, 8 * n)] (Fr rsp 6 0) ∧
          Mem.Mapped (Fr rsp 6 0) (FState.split (Fr rsp 6 0) t.dmem).frame))⦄
      (reverseLoops rsp ra)
      ⪯[(ofStateRepr MachineData.dmem).comp ((ofStateRepr (FState.split (Fr rsp 6 0))).comp
        (ofStateRepr fun s : FState => outView 8 64 rdi n s.dmem))]
      (reverseArrays n)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = rsp + 8 ∧ v = (), estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (reverseRegs_refines_Arrays rsp ra)
    ⟨(reverseRegs.refines rdi (BitVec.ofNat 64 n) rax rbx rbp r12 r13 r14 r15 rsp ra).le_wrp_of_pre fun _ h => h.1⟩

theorem reverseLoops_refines_Pure {rdi rax rbx rbp r12 r13 r14 r15 : BitVec 64} {n : Nat}
    {a : Array (BitVec 64)} :
    ⦃fun t => (RegsRel [(.rdi, rdi), (.rsi, BitVec.ofNat 64 n), (.rax, rax), (.rsp, rsp), (.rbx, rbx), (.rbp, rbp),
        (.r12, r12), (.r13, r13), (.r14, r14), (.r15, r15)] t ∧
      ((rsp ≐ₛ rsp ∧ retAddrAt t.dmem rsp = some ra) ∧
        (BitVec.ofNat 64 n ≐ₙ n ∧ ArrayLayout 8 64 [] rdi n (FState.split (Fr rsp 6 0) t.dmem).dmem ∧
          Mem.Blocks.Disjoint [(rdi, 8 * n)] (Fr rsp 6 0) ∧
          Mem.Mapped (Fr rsp 6 0) (FState.split (Fr rsp 6 0) t.dmem).frame))) ∧
      outView 8 64 rdi n (FState.split (Fr rsp 6 0) t.dmem).dmem = a⦄
      (reverseLoops rsp ra)
      ⪯[memToArray 8 64 rsp rdi 6 n]
      (reversePure n a)
      ⦃fun _ _ _ => True; (fun l av t => l = ra ∧ t.regs.get64 .rsp = rsp + 8 ∧
        outView 8 64 rdi n (FState.split (Fr rsp 6 0) t.dmem).dmem = av, estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (reversePure.synth_spec n a)
    ⟨(reverseLoops_refines_Arrays rsp ra).le_wrp_of_pre fun _ h => h.1⟩

end

section
variable [Host] [FunDecls] [Embeds swap] [Embeds reverse] (s : MachineData) (ra : Int64)

theorem reverse_refines_Pure (hg : FunDecls.at (label "_swap") = some ⟨swap⟩) {A : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = A) (hrsi : (s.push64 ra).regs.get64 .rsi = BitVec.ofNat 64 n)
    (hmem : ReverseArray (s.push64 ra).dmem A ((s.push64 ra).regs.get64 .rsp) n) :
    ⦃(· = s.push64 ra)⦄ reverse
      ⪯[machineToArray 8 64 ((s.push64 ra).regs.get64 .rsp) A 6 n]
      (reversePure n (words 8 64 (s.push64 ra).dmem A n).toArray)
      ⦃fun _ _ _ => True; fun a av t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp ∧
        outView 8 64 A n (FState.split (Fr ((s.push64 ra).regs.get64 .rsp) 6 0) t.dmem).dmem = av⦄ := by
  have hr : retAddrAt (s.push64 ra).dmem ((s.push64 ra).regs.get64 .rsp) = some ra := by
    have h := MachineData.retAddr_push64 s ra
    rw [MachineData.retAddr_eq] at h
    exact h
  exact Refinement.comp_le (by grind) (by grind) (by grind)
    (reverseLoops_refines_Pure ((s.push64 ra).regs.get64 .rsp) ra (rdi := A)
      (rax := (s.push64 ra).regs.get64 .rax) (rbx := (s.push64 ra).regs.get64 .rbx)
      (rbp := (s.push64 ra).regs.get64 .rbp) (r12 := (s.push64 ra).regs.get64 .r12)
      (r13 := (s.push64 ra).regs.get64 .r13) (r14 := (s.push64 ra).regs.get64 .r14)
      (r15 := (s.push64 ra).regs.get64 .r15))
    ⟨(reverseLoops.refines hg ((s.push64 ra).regs.get64 .rsp) ra).le_wrp_of_pre fun t ht => by
      subst ht; exact ⟨rfl, MachineData.retAddr_push64 s ra⟩⟩

omit [Host] [FunDecls] [Embeds swap] [Embeds reverse] in
@[grind →] theorem words_eq_reverse_of_outView {m m' : DataMem} {A : BitVec 64} {n : Nat}
    (h : outView 8 64 A n m' = (words 8 64 m A n).toArray.reverse) :
    words 8 64 m' A n = (words 8 64 m A n).reverse := by
  have := congrArg Array.toList h
  simpa only [outView, List.toList_toArray, Array.toList_reverse] using this

/-- What the x64 text computes: started at `s.push64 ra` with `rdi` pointing to the array and `rsi`
holding its length `n`, it returns to `ra` with the stack pointer of the caller, and the array holds
the reverse of its input. -/
theorem reverse_correct (hg : FunDecls.at (label "_swap") = some ⟨swap⟩) {A : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = A) (hrsi : (s.push64 ra).regs.get64 .rsi = BitVec.ofNat 64 n)
    (hmem : ReverseArray (s.push64 ra).dmem A ((s.push64 ra).regs.get64 .rsp) n) :
    Triple reverse (fun t => t = s.push64 ra) (fun _ _ => True)
      (fun a t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp
        ∧ words 8 64 t.dmem A n = (words 8 64 (s.push64 ra).dmem A n).reverse) := by
  have h := (reverse_refines_Pure s ra hg hrdi hrsi hmem).transport
    (reversePure_spec (size_words_toArray _ _ _))
  refine ⟨fun t ht => WP.wp_mono (x := reverse) (fun _ _ _ => trivial) ?_ t (h.le_wp t (by grind))⟩
  intro a t hE
  have hA := hmem.apart
  have hn := hmem.len
  grind [outView_split]

end

end Distillery.Kraken
