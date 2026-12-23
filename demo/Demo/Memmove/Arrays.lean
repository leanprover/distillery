import Demo.Memmove.Frame
import Demo.ArraysFrame

/-!
# `memmove` over arrays

`memmoveArrays₀` is `memmoveFrame` over the destination array, synthesized by `distill`, and
`memmoveArrays` is `memmoveArrays₀` with the array reads in place. The source array is the parameter
`a`, named by its base address `S`. The destination of `n` bytes lies at `O`. The layout
`ArrayLayout 1 8 [(S, a)] O n` of `dmem` places the source apart from the destination, so this
layer keeps only the runs where the two regions do not overlap. The test of the copy direction,
whether `S ≤ O`, is the parameter `back`. The loop word of each loop holds the number `i`: the
forward loop counts up from `0` and copies the byte `i`, the backward loop counts down from `n` and
copies the byte `i - 1`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Distillery.Kraken.WordNat

namespace Distillery.Kraken

/-- The source array at `S` and the destination array at `O` are apart from the frame `bs`. -/
def MoveApart (bs : List (BitVec 64 × Nat)) (S O : BitVec 64) (n : Nat) : Prop :=
  Mem.Blocks.Disjoint [(S, 1 * n)] bs ∧ Mem.Blocks.Disjoint [(O, 1 * n)] bs

@[grind =] theorem moveApart_eq {bs : List (BitVec 64 × Nat)} {S O : BitVec 64} {n : Nat} :
    MoveApart bs S O n = (Mem.Blocks.Disjoint [(S, 1 * n)] bs ∧ Mem.Blocks.Disjoint [(O, 1 * n)] bs) := rfl

distill_def memmoveArrays₀ (O S : BitVec 64) (r₀ : BitVec 64) (n : Nat) (a : Array (BitVec 8)) (back : Bool) :
    StateT (Array (BitVec 8)) Demonic Unit from
  ⦃fun s => CondCode.nc.cmp O S ≐ back ∧ S ≐ₐ a ∧ a.size = n ∧ ArrayLayout 1 8 [(S, a)] O n s.dmem ∧
    MoveApart (Fr r₀ 0 0) S O n⦄
  (memmoveFrame O S (BitVec.ofNat 64 n) r₀) ⪯[ofStateRepr fun s : FState => outView 1 8 O n s.dmem]
    memmoveArrays₀
  ⦃fun _ _ _ => True; estack⟨⟩⦄
  using [memmoveFrame, St.RefSpec.forIn_lockstep_bind_unit (R := _)]
    invariants
    · fun (v : BitVec 64) (s : FState) (i : Nat) =>
        v ≐ₙ i ∧ 0 < i ∧ i ≤ n ∧ a.size = n ∧ ArrayLayout 1 8 [(S, a)] O n s.dmem ∧
          MoveApart (Fr r₀ 0 0) S O n
    · fun (v : BitVec 64) (s : FState) (i : Nat) =>
        v ≐ₙ i ∧ i < n ∧ a.size = n ∧ ArrayLayout 1 8 [(S, a)] O n s.dmem ∧
          MoveApart (Fr r₀ 0 0) S O n
    with finish

sym_simp_def memmoveArrays (n : Nat) (a : Array (BitVec 8)) (back : Bool) :
    StateT (Array (BitVec 8)) Demonic Unit from memmoveArrays₀ n a back
  using kraken [memmoveArrays₀, BitVec.setWidth_setWidth_of_le, St.condState_const, beq_eq_true_eq,
    bne_eq_true_eq, beq_eq_false_iff_ne, Bool.not_eq_true']

/--
info: def Distillery.Kraken.memmoveArrays : Nat → Array (BitVec 8) → Bool → StateT (Array (BitVec 8)) Demonic Unit :=
fun n a back =>
  if back = true then
    if n = 0 then pure PUnit.unit
    else do
      let mut i := n
      repeat'
        modify fun o => o.set! (i - 1) a[i - 1]!
        if ¬i - 1 = 0 then 
          i := i - 1
        else
          break
  else
    if n = 0 then pure PUnit.unit
    else do
      let mut i := 0
      repeat'
        modify fun o => o.set! i a[i]!
        if ¬n = i + 1 then 
          i := i + 1
        else
          break
-/
#guard_msgs in
#print memmoveArrays

theorem memmoveArrays.refines (O S : BitVec 64) (r₀ : BitVec 64) (n : Nat) (a : Array (BitVec 8))
    (back : Bool) :
    ⦃fun s => CondCode.nc.cmp O S ≐ back ∧ S ≐ₐ a ∧ a.size = n ∧ ArrayLayout 1 8 [(S, a)] O n s.dmem ∧
      MoveApart (Fr r₀ 0 0) S O n⦄
      (memmoveFrame O S (BitVec.ofNat 64 n) r₀) ⪯[ofStateRepr fun s : FState => outView 1 8 O n s.dmem]
      (memmoveArrays n a back) ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  memmoveArrays.synth_spec n a back ▸ memmoveArrays₀.synth_spec O S r₀ n a back

end Distillery.Kraken
