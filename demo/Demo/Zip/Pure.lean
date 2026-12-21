import Demo.Pure
import Demo.Zip.Arrays

/-!
# What `zipWithAdd` computes, from the array program

`zipWithAddPure` is `zipWithAddArrays` without state, synthesized by `distill` under
`Concretization.dropState`. The output array becomes a value: `zipWithAddPure n a b o` starts from
the initial output array `o` and returns the final one, as the return relation `fun _ av t => t ≐ av`
states. The loop of `zipWithAddPure` has the mutable variables `i` for the index and `o` for the array,
and the invariant `c ≐ j ∧ t ≐ arr` relates the concrete index `c` and the state `t` to the abstract
pair `(j, arr)`. `wrp_modify_bind_dropState` turns each `modify fun o => o.set! i v` into the
assignment `o := o.set! i w`, and the value solver abstracts `v` to `w`.

`zipWithAddPure_spec` states the result of `zipWithAddPure`: the array `Array.zipWith (· + ·) a b`.
`vcgen` proves it with the loop invariant "the first `i` cells hold the sums" and the measure `n - i`,
and `finish` closes the verification conditions.

`Refinement.comp_le` composes the refinements of the layers into `zipWithAdd_refines_Pure`, from the
x64 text to `zipWithAddPure` on the input arrays. `grind` closes the side conditions of each
composition: the concretization lemmas are `grind norm` rules, and the facts that the next layer
assumes, such as `ZipArrays.layout`, are `grind` rules next to their definitions.
`zipWithAdd_correct` is one `Refinement.transport` of the composition and `zipWithAddPure_spec`, with
the output array read back as memory words.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred ofStateRepr_post_post)
open scoped Program.WP

set_option experimental.vcgen true

namespace Distillery.Kraken

/-- The memory at the entry of `zipWithAdd`: arrays `A`, `B` and `O` of `n` mapped words, the output
array apart from the inputs, and all three apart from the return slot at `rsp`. -/
structure ZipArrays (m : DataMem) (A B O rsp : BitVec 64) (n : Nat) : Prop where
  len : n < 2 ^ 61
  mapA : Mem.Mapped [(A, 8 * n)] m
  mapB : Mem.Mapped [(B, 8 * n)] m
  mapO : Mem.Mapped [(O, 8 * n)] m
  disjA : Mem.Blocks.Disjoint [(O, 8 * n)] [(A, 8 * n)]
  disjB : Mem.Blocks.Disjoint [(O, 8 * n)] [(B, 8 * n)]
  apart : ZipApart (Fr rsp 0 0) A B O n

attribute [grind →] ZipArrays.apart

theorem ZipArrays.inputAt {m : DataMem} {O p : BitVec 64} {n : Nat} (hn : n < 2 ^ 61)
    (hmap : Mem.Mapped [(p, 8 * n)] m) (hd : Mem.Blocks.Disjoint [(O, 8 * n)] [(p, 8 * n)]) :
    InputAt 8 64 m O n p (words 8 64 m p n).toArray := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [size_words_toArray]
  · exact hn
  · exact hmap
  · exact hd

@[grind →] theorem ZipArrays.layout {m : DataMem} {A B O rsp : BitVec 64} {n : Nat}
    (h : ZipArrays m A B O rsp n) :
    ArrayLayout 8 64 [(A, (words 8 64 m A n).toArray), (B, (words 8 64 m B n).toArray)] O n
      (FState.split (Fr rsp 0 0) m).dmem where
  width := by omega
  bits := rfl
  len := h.len
  mapped := Mapped.split h.mapO h.apart.2.2
  inputs := ⟨(ZipArrays.inputAt h.len h.mapA h.disjA).split (by omega)
      (by rw [size_words_toArray]; exact h.apart.1),
    (ZipArrays.inputAt h.len h.mapB h.disjB).split (by omega)
      (by rw [size_words_toArray]; exact h.apart.2.1), trivial⟩

/-! ## The program without state -/

distill_def zipWithAddPure (n : Nat) (a b o : Array (BitVec 64)) : Demonic (Array (BitVec 64)) from
  ⦃fun t => t ≐ o⦄ (zipWithAddArrays n a b) ⪯[Concretization.dropState] zipWithAddPure
    ⦃fun _ av t => t ≐ av; estack⟨⟩⦄
  using [zipWithAddArrays, wrp_forIn_bind_dropState _ _ _ (_, _)]
  invariants
  · fun (c : Nat) (t : Array (BitVec 64)) (p : Nat × Array (BitVec 64)) => match p with
    | (j, arr) => c ≐ j ∧ t ≐ arr
  · fun (c : Nat) (t : Array (BitVec 64)) (p : Nat × Array (BitVec 64)) => match p with
    | (j, arr) => c ≐ j ∧ t ≐ arr

#print zipWithAddPure

theorem zipWithAddPure_spec {n : Nat} {a b o : Array (BitVec 64)} (ha : a.size = n)
    (hb : b.size = n) (ho : o.size = n) :
    ⦃True⦄ zipWithAddPure n a b o ⦃fun r => r = Array.zipWith (· + ·) a b⦄ := by
  vcgen [zipWithAddPure]
    invariants
    · WhileInvariant.mk fun (done : Bool) (p : Nat × Array (BitVec 64)) =>
        (done = true → p.2 = Array.zipWith (· + ·) a b) ∧
          (done = false → p.1 < n ∧ p.2.size = n ∧ ∀ j < p.1, p.2[j]! = a[j]! + b[j]!)
    · Variant.ofMeasure fun (p : Nat × Array (BitVec 64)) => n - p.1
    simp [Variant.evalsBelow_ofMeasure_nat]
    with finish

/-! ## The chain of refinements -/

section
variable (r₀ : BitVec 64) (ra : Int64)

theorem zipWithAddRegs₀_refines_Arrays {A B O : BitVec 64} {n : Nat} {a b : Array (BitVec 64)} :
    ⦃fun m => (r₀ ≐ₛ r₀ ∧ retAddrAt m r₀ = some ra) ∧
      (A ≐ₐ a ∧ B ≐ₐ b ∧ a.size = n ∧ b.size = n ∧
        ArrayLayout 8 64 [(A, a), (B, b)] O n (FState.split (Fr r₀ 0 0) m).dmem ∧
        ZipApart (Fr r₀ 0 0) A B O n)⦄
      (zipWithAddRegs₀ A B O (BitVec.ofNat 64 n) r₀ r₀ ra)
      ⪯[(ofStateRepr (FState.split (Fr r₀ 0 0))).comp (ofStateRepr fun s : FState => outView 8 64 O n s.dmem)]
      (zipWithAddArrays n a b)
      ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (zipWithAddArrays.refines A B O r₀ n a b)
    ⟨(zipWithAddFrame.refines A B O (BitVec.ofNat 64 n) r₀ r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

theorem zipWithAddLoops_refines_Arrays {A B O : BitVec 64} {n : Nat} {a b : Array (BitVec 64)} :
    ⦃fun t => RegsRel [(.rdi, A), (.rsi, B), (.rdx, O), (.rcx, BitVec.ofNat 64 n),
        (.rsp, r₀)] t ∧
      ((r₀ ≐ₛ r₀ ∧ retAddrAt t.dmem r₀ = some ra) ∧
        (A ≐ₐ a ∧ B ≐ₐ b ∧ a.size = n ∧ b.size = n ∧
          ArrayLayout 8 64 [(A, a), (B, b)] O n (FState.split (Fr r₀ 0 0) t.dmem).dmem ∧
          ZipApart (Fr r₀ 0 0) A B O n))⦄
      (zipWithAddLoops r₀ ra)
      ⪯[(ofStateRepr MachineData.dmem).comp ((ofStateRepr (FState.split (Fr r₀ 0 0))).comp
        (ofStateRepr fun s : FState => outView 8 64 O n s.dmem))]
      (zipWithAddArrays n a b)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧ v = (), estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (zipWithAddRegs₀_refines_Arrays r₀ ra)
    ⟨(zipWithAddRegs₀.synth_spec A B O (BitVec.ofNat 64 n) r₀ r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

theorem zipWithAddLoops_refines_Pure {A B O : BitVec 64} {n : Nat} {a b o : Array (BitVec 64)} :
    ⦃fun t => RegsRel [(.rdi, A), (.rsi, B), (.rdx, O), (.rcx, BitVec.ofNat 64 n),
        (.rsp, r₀)] t ∧
      ((r₀ ≐ₛ r₀ ∧ retAddrAt t.dmem r₀ = some ra) ∧
        (A ≐ₐ a ∧ B ≐ₐ b ∧ a.size = n ∧ b.size = n ∧
          ArrayLayout 8 64 [(A, a), (B, b)] O n (FState.split (Fr r₀ 0 0) t.dmem).dmem ∧
          ZipApart (Fr r₀ 0 0) A B O n)) ∧
      outView 8 64 O n (FState.split (Fr r₀ 0 0) t.dmem).dmem = o⦄
      (zipWithAddLoops r₀ ra)
      ⪯[memToArray 8 64 r₀ O 0 n]
      (zipWithAddPure n a b o)
      ⦃fun _ _ _ => True; (fun l av t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧
        outView 8 64 O n (FState.split (Fr r₀ 0 0) t.dmem).dmem = av, estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (zipWithAddPure.synth_spec n a b o)
    ⟨(zipWithAddLoops_refines_Arrays r₀ ra).le_wrp_of_pre fun _ h => ⟨h.1, h.2.1⟩⟩

end

section
variable [Host] [FunDecls] [Embeds zipWithAdd] (s : MachineData) (ra : Int64)

theorem zipWithAdd_refines_Pure {A B O : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = A) (hrsi : (s.push64 ra).regs.get64 .rsi = B)
    (hrdx : (s.push64 ra).regs.get64 .rdx = O) (hrcx : (s.push64 ra).regs.get64 .rcx = BitVec.ofNat 64 n)
    (hmem : ZipArrays (s.push64 ra).dmem A B O ((s.push64 ra).regs.get64 .rsp) n) :
    ⦃(· = s.push64 ra)⦄ zipWithAdd
      ⪯[machineToArray 8 64 ((s.push64 ra).regs.get64 .rsp) O 0 n]
      (zipWithAddPure n (words 8 64 (s.push64 ra).dmem A n).toArray
        (words 8 64 (s.push64 ra).dmem B n).toArray (words 8 64 (s.push64 ra).dmem O n).toArray)
      ⦃fun _ _ _ => True; fun a av t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp ∧
        outView 8 64 O n (FState.split (Fr ((s.push64 ra).regs.get64 .rsp) 0 0) t.dmem).dmem = av⦄ := by
  have hr : retAddrAt (s.push64 ra).dmem ((s.push64 ra).regs.get64 .rsp) = some ra := by
    have h := MachineData.retAddr_push64 s ra
    rw [MachineData.retAddr_eq] at h
    exact h
  exact Refinement.comp_le (by grind) (by grind) (by grind)
    (zipWithAddLoops_refines_Pure ((s.push64 ra).regs.get64 .rsp) ra (A := A) (B := B))
    ⟨(zipWithAddLoops.refines ((s.push64 ra).regs.get64 .rsp) ra).le_wrp_of_pre fun t ht => by
      subst ht; exact ⟨rfl, MachineData.retAddr_push64 s ra⟩⟩

/-! ## The machine code -/

omit [Host] [FunDecls] [Embeds zipWithAdd] in
@[grind →] theorem words_eq_zipWith_of_outView {m m' : DataMem} {A B O : BitVec 64} {n : Nat}
    (h : outView 8 64 O n m' = Array.zipWith (· + ·) (words 8 64 m A n).toArray (words 8 64 m B n).toArray) :
    words 8 64 m' O n = List.zipWith (· + ·) (words 8 64 m A n) (words 8 64 m B n) := by
  have := congrArg Array.toList h
  simpa only [outView, List.toList_toArray, Array.toList_zipWith] using this

/-- What the x64 text computes: started at `s.push64 ra` with `rdi`, `rsi`, `rdx` pointing to the
arrays and `rcx` holding their length `n`, it returns to `ra` with the stack pointer of the caller,
and the output array holds `List.zipWith (· + ·)` of the inputs. -/
theorem zipWithAdd_correct {A B O : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = A) (hrsi : (s.push64 ra).regs.get64 .rsi = B)
    (hrdx : (s.push64 ra).regs.get64 .rdx = O) (hrcx : (s.push64 ra).regs.get64 .rcx = BitVec.ofNat 64 n)
    (hmem : ZipArrays (s.push64 ra).dmem A B O ((s.push64 ra).regs.get64 .rsp) n) :
    Triple zipWithAdd (fun t => t = s.push64 ra) (fun _ _ => True)
      (fun a t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp
        ∧ words 8 64 t.dmem O n = List.zipWith (· + ·) (words 8 64 (s.push64 ra).dmem A n)
            (words 8 64 (s.push64 ra).dmem B n)) := by
  have h := (zipWithAdd_refines_Pure s ra hrdi hrsi hrdx hrcx hmem).transport
    (zipWithAddPure_spec (size_words_toArray _ _ _) (size_words_toArray _ _ _) (size_words_toArray _ _ _))
  refine ⟨fun t ht => WP.wp_mono (x := zipWithAdd) (fun _ _ _ => trivial) ?_ t (h.le_wp t (by grind))⟩
  intro a t hE
  have hO := hmem.apart.2.2
  have hn := hmem.len
  grind [outView_split]
end

end Distillery.Kraken
