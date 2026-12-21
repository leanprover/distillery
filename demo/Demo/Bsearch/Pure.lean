import Demo.Pure
import Demo.Bsearch.Arrays

/-!
# What the binary search computes, from the array program

`bsearchPure` is `bsearchArrays` without state, synthesized by `distill` under
`Concretization.dropState`, and returns the search result. The array program only reads, so its
state is `()`, and the abstract loop value `(lo, hi, res)` holds the bounds and the result.

`bsearchPure_spec` states the result of `bsearchPure`: the index of an occurrence of `key` in a
sorted `a`, or `none` when `a` holds no `key`. `vcgen` proves it with the invariant "every word below
`lo` is less than `key`, and every word from `hi` is greater than `key`" and the measure `hi - lo`.

`Refinement.comp_le` composes the refinements of the layers into `bsearch_refines_Pure`, from the x64
text to `bsearchPure` on the words at `A`. `bsearch_correct` is one `Refinement.transport` of the
composition and `bsearchPure_spec`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred ofStateRepr_post_post)
open scoped Program.WP

set_option experimental.vcgen true

namespace Distillery.Kraken

/-! ## The program without state -/

distill_def bsearchPure (key : BitVec 64) (n : Nat) (a : Array (BitVec 64)) :
    Demonic (Option Nat) from
  ⦃fun _ => True⦄ (bsearchArrays key n a) ⪯[Concretization.dropState] bsearchPure
    ⦃fun v av _ => v ≐ av; estack⟨⟩⦄
  using [bsearchArrays, wrp_forIn_bind_dropState _ _ _ _]
  invariants
  · fun (c : Nat × Nat × Option Nat) (_ : Unit) (p : Nat × Nat × Option Nat) => c ≐ p
  · fun (c : Nat × Nat × Option Nat) (_ : Unit) (p : Nat × Nat × Option Nat) => c ≐ p

/--
info: def Distillery.Kraken.bsearchPure : BitVec 64 → Nat → Array (BitVec 64) → Demonic (Option Nat) :=
fun key n a => do
  let mut a_1 := (0, n, none)
  repeat'
    have i : Nat × Nat × Option Nat := (a_1.fst, a_1.snd.fst, a_1.snd.snd)
    have o : PUnit := PUnit.unit
    if i.snd.fst ≤ i.fst then 
      a_1 := (i.fst, i.snd.fst, none)
      break
    else
      if a[i.fst + (i.snd.fst - i.fst) / 2]!.toInt < key.toInt then 
        a_1 := (i.fst + (i.snd.fst - i.fst) / 2 + 1, i.snd.fst, i.snd.snd)
      else
        if a[i.fst + (i.snd.fst - i.fst) / 2]!.toInt ≤ key.toInt then 
          a_1 := (i.fst, i.snd.fst, some (i.fst + (i.snd.fst - i.fst) / 2))
          break
        else
          a_1 := (i.fst, i.fst + (i.snd.fst - i.fst) / 2, i.snd.snd)
  have i : Nat × Nat × Option Nat := (a_1.fst, a_1.snd.fst, a_1.snd.snd)
  have o : PUnit := PUnit.unit
  pure i.snd.snd
-/
#guard_msgs in
#print bsearchPure

def IntSorted (a : Array (BitVec 64)) (hi : Nat) : Prop :=
  ∀ i j, i ≤ j → j < hi → a[i]!.toInt ≤ a[j]!.toInt

theorem IntSorted.le_of_le {a : Array (BitVec 64)} {hi i j : Nat} (hs : IntSorted a hi) (hij : i ≤ j)
    (hj : j < hi) : a[i]!.toInt ≤ a[j]!.toInt :=
  hs i j hij hj

grind_pattern IntSorted.le_of_le => IntSorted a hi, a[i]!, a[j]!

theorem bsearchPure_spec {key : BitVec 64} {n : Nat} {a : Array (BitVec 64)} (hs : IntSorted a n)
    (ha : a.size = n) :
    ⦃True⦄ bsearchPure key n a
      ⦃fun o => (∃ j < n, encodeIdx o = BitVec.ofNat 64 j ∧ a[j]! = key) ∨
          (encodeIdx o = -1 ∧ ∀ j < n, a[j]! ≠ key)⦄ := by
  vcgen [bsearchPure]
    invariants
    · WhileInvariant.mk fun (done : Bool) (iko : Nat × Nat × Option Nat) =>
        (done = false → iko.1 ≤ iko.2.1 ∧ iko.2.1 ≤ n ∧ (∀ j < iko.1, a[j]!.toInt < key.toInt) ∧
          (∀ j, iko.2.1 ≤ j → j < n → key.toInt < a[j]!.toInt)) ∧
        (done = true → (∃ j < n, encodeIdx iko.2.2 = BitVec.ofNat 64 j ∧ a[j]! = key) ∨
          (encodeIdx iko.2.2 = -1 ∧ ∀ j < n, a[j]! ≠ key))
    · Variant.ofMeasure fun (iko : Nat × Nat × Option Nat) => iko.2.1 - iko.1
    simp [Variant.evalsBelow_ofMeasure_nat]
    with finish

/-! ## The chain of refinements -/

/-- The memory at the entry of the binary search: `n` mapped words at `A`, apart from the return slot
at `rsp`. -/
structure SearchWords (m : DataMem) (A rsp : BitVec 64) (n : Nat) : Prop where
  len : n < 2 ^ 61
  map : Mem.Mapped [(A, 8 * n)] m
  apart : Mem.Blocks.Disjoint [(A, 8 * n)] (Fr rsp 0 0)

attribute [grind →] SearchWords.len SearchWords.map SearchWords.apart

@[grind =] theorem WordNat_eq {w : Nat} (x : BitVec w) (n : Nat) : WordNat x n = (x = BitVec.ofNat w n) := rfl

@[grind =] theorem IdxWord_eq (v : BitVec 64) (o : Option Nat) : IdxWord v o = (v = encodeIdx o) := rfl

@[grind =] theorem toList_words_toArray (m : DataMem) (p : BitVec 64) (n : Nat) :
    (words 8 64 m p n).toArray.toList = words 8 64 m p n := rfl

section
variable (r₀ : BitVec 64) (ra : Int64)

theorem bsearchRegs₀_refines_Arrays {A key rax : BitVec 64} {n : Nat} {a : Array (BitVec 64)} :
    ⦃fun m => (r₀ ≐ₛ r₀ ∧ retAddrAt m r₀ = some ra) ∧
      (A ≐ₐ a ∧ a.size = n ∧ n < 2 ^ 61 ∧ words 8 64 (FState.split (Fr r₀ 0 0) m).dmem A a.size = a.toList ∧
        Mem.Mapped [(A, 8 * a.size)] (FState.split (Fr r₀ 0 0) m).dmem ∧
        Mem.Blocks.Disjoint [(A, 8 * a.size)] (Fr r₀ 0 0))⦄
      (bsearchRegs₀ A (BitVec.ofNat 64 n) key rax r₀ r₀ ra)
      ⪯[(ofStateRepr (FState.split (Fr r₀ 0 0))).comp (ofStateRepr fun _ : FState => ())]
      (bsearchArrays key n a)
      ⦃fun v o _ => PureRefinement v o True IdxWord; estack⟨⟩⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (bsearchArrays.refines A key rax r₀ n a)
    ⟨(bsearchFrame.refines A (BitVec.ofNat 64 n) key rax r₀ r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

theorem bsearchLoops_refines_Arrays [Host] [Embeds bsearch] {A key rax : BitVec 64} {n : Nat}
    {a : Array (BitVec 64)} :
    ⦃fun t => RegsRel [(.rdi, A), (.rsi, BitVec.ofNat 64 n), (.rdx, key), (.rax, rax), (.rsp, r₀)] t ∧
      ((r₀ ≐ₛ r₀ ∧ retAddrAt t.dmem r₀ = some ra) ∧
        (A ≐ₐ a ∧ a.size = n ∧ n < 2 ^ 61 ∧ words 8 64 (FState.split (Fr r₀ 0 0) t.dmem).dmem A a.size = a.toList ∧
          Mem.Mapped [(A, 8 * a.size)] (FState.split (Fr r₀ 0 0) t.dmem).dmem ∧
          Mem.Blocks.Disjoint [(A, 8 * a.size)] (Fr r₀ 0 0)))⦄
      (bsearchLoops r₀ ra)
      ⪯[(ofStateRepr MachineData.dmem).comp ((ofStateRepr (FState.split (Fr r₀ 0 0))).comp
        (ofStateRepr fun _ : FState => ()))]
      (bsearchArrays key n a)
      ⦃fun _ _ _ => True; (fun l o t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧
        t.regs.get64 .rax = encodeIdx o, estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (bsearchRegs₀_refines_Arrays r₀ ra)
    ⟨(bsearchRegs₀.synth_spec A (BitVec.ofNat 64 n) key rax r₀ r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

theorem bsearchLoops_refines_Pure [Host] [Embeds bsearch] {A key rax : BitVec 64} {n : Nat}
    {a : Array (BitVec 64)} :
    ⦃fun t => (RegsRel [(.rdi, A), (.rsi, BitVec.ofNat 64 n), (.rdx, key), (.rax, rax), (.rsp, r₀)] t ∧
      ((r₀ ≐ₛ r₀ ∧ retAddrAt t.dmem r₀ = some ra) ∧
        (A ≐ₐ a ∧ a.size = n ∧ n < 2 ^ 61 ∧ words 8 64 (FState.split (Fr r₀ 0 0) t.dmem).dmem A a.size = a.toList ∧
          Mem.Mapped [(A, 8 * a.size)] (FState.split (Fr r₀ 0 0) t.dmem).dmem ∧
          Mem.Blocks.Disjoint [(A, 8 * a.size)] (Fr r₀ 0 0)))) ∧ True⦄
      (bsearchLoops r₀ ra)
      ⪯[((ofStateRepr MachineData.dmem).comp ((ofStateRepr (FState.split (Fr r₀ 0 0))).comp
        (ofStateRepr fun _ : FState => ()))).comp (Concretization.dropState (σ := Unit))]
      (bsearchPure key n a)
      ⦃fun _ _ _ => True; (fun l o t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧
        t.regs.get64 .rax = encodeIdx o, estack⟨⟩)⦄ :=
  Refinement.comp_le (by grind) (by grind) (by grind) (bsearchPure.synth_spec key n a)
    ⟨(bsearchLoops_refines_Arrays r₀ ra).le_wrp_of_pre fun _ h => h.1⟩

end

section
variable [Host] [FunDecls] [Embeds bsearch] (s : MachineData) (ra : Int64)

theorem bsearch_refines_Pure {A key : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = A) (hrsi : (s.push64 ra).regs.get64 .rsi = BitVec.ofNat 64 n)
    (hrdx : (s.push64 ra).regs.get64 .rdx = key)
    (hmem : SearchWords (s.push64 ra).dmem A ((s.push64 ra).regs.get64 .rsp) n) :
    ⦃(· = s.push64 ra)⦄ bsearch
      ⪯[(ofStateRepr abs).comp (((ofStateRepr MachineData.dmem).comp
        ((ofStateRepr (FState.split (Fr ((s.push64 ra).regs.get64 .rsp) 0 0))).comp
        (ofStateRepr fun _ : FState => ()))).comp (Concretization.dropState (σ := Unit)))]
      (bsearchPure key n (words 8 64 (s.push64 ra).dmem A n).toArray)
      ⦃fun _ _ _ => True; fun a o t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp ∧
        t.regs.get64 .rax = encodeIdx o⦄ := by
  have hr : retAddrAt (s.push64 ra).dmem ((s.push64 ra).regs.get64 .rsp) = some ra := by
    have h := MachineData.retAddr_push64 s ra
    rw [MachineData.retAddr_eq] at h
    exact h
  exact Refinement.comp_le (by grind) (by grind) (by grind [words_split, Mapped.split])
    (bsearchLoops_refines_Pure ((s.push64 ra).regs.get64 .rsp) ra (A := A) (key := key)
      (rax := (s.push64 ra).regs.get64 .rax))
    ⟨(bsearchLoops.refines ((s.push64 ra).regs.get64 .rsp) ra).le_wrp_of_pre fun t ht => by
      subst ht; exact ⟨rfl, MachineData.retAddr_push64 s ra⟩⟩

/-- What the x64 text of the binary search computes: started at `s.push64 ra` with `rdi` pointing to
`n` words sorted by signed order, `rsi` holding `n` and `rdx` holding `key`, it returns to `ra` with
the stack pointer of the caller, and `rax` holds an index of `key` among the words, or `-1` when no
word is `key`. -/
theorem bsearch_correct {A key : BitVec 64} {n : Nat}
    (hrdi : (s.push64 ra).regs.get64 .rdi = A) (hrsi : (s.push64 ra).regs.get64 .rsi = BitVec.ofNat 64 n)
    (hrdx : (s.push64 ra).regs.get64 .rdx = key)
    (hmem : SearchWords (s.push64 ra).dmem A ((s.push64 ra).regs.get64 .rsp) n)
    (hsorted : ∀ i j, i ≤ j → j < n → ((words 8 64 (s.push64 ra).dmem A n).toArray[i]!).toInt
      ≤ ((words 8 64 (s.push64 ra).dmem A n).toArray[j]!).toInt) :
    Triple bsearch (fun t => t = s.push64 ra) (fun _ _ => True)
      (fun a t => a = ra ∧ t.regs.get64 .rsp = s.regs.get64 .rsp ∧
        ((∃ j < n, t.regs.get64 .rax = BitVec.ofNat 64 j ∧ (words 8 64 (s.push64 ra).dmem A n).toArray[j]! = key) ∨
          (t.regs.get64 .rax = -1 ∧ ∀ j < n, (words 8 64 (s.push64 ra).dmem A n).toArray[j]! ≠ key))) := by
  have hs : IntSorted (words 8 64 (s.push64 ra).dmem A n).toArray n := hsorted
  clear hsorted
  have h := (bsearch_refines_Pure s ra hrdi hrsi hrdx hmem).transport
    (bsearchPure_spec (key := key) hs (size_words_toArray _ _ _))
  refine ⟨fun t ht => WP.wp_mono (x := bsearch) (fun _ _ _ => trivial) ?_ t (h.le_wp t (by grind))⟩
  intro a t hE
  grind

end

end Distillery.Kraken
