import Demo.Bsearch.Frame
import Demo.ArraysFrame

/-!
# The binary search over an array

`bsearchArrays₀` is `bsearchFrame` over the array of `n` words at `A`, synthesized by `distill`. The array is
the parameter `a`, and the program only reads it, so the abstract state is `Unit`. The bounds of the
search are numbers: the word `lo` holds `i` and the word `hi` holds `k`, with `i ≤ k ≤ n`. While the
loop runs, the result is `none`. The loop leaves with the optional index whose word (`IdxWord`) the
result register holds, and the program returns it.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Distillery.Kraken.WordNat

namespace Distillery.Kraken

distill_def bsearchArrays₀ (A key rax : BitVec 64) (r₀ : BitVec 64) (n : Nat) (a : Array (BitVec 64)) :
    StateT Unit Demonic (Option Nat) from
  ⦃fun s => A ≐ₐ a ∧ a.size = n ∧ n < 2 ^ 61 ∧ words 8 64 s.dmem A a.size = a.toList ∧
    Mem.Mapped [(A, 8 * a.size)] s.dmem ∧ Mem.Blocks.Disjoint [(A, 8 * a.size)] (Fr r₀ 0 0)⦄
  (bsearchFrame A (BitVec.ofNat 64 n) key rax r₀) ⪯[ofStateRepr (fun _ : FState => ())] bsearchArrays₀
  ⦃fun v o _ => PureRefinement v o True IdxWord; estack⟨⟩⦄
  using [bsearchFrame, St.RefSpec.forIn_lockstep_bind _ _ _ (_, _, none)]
    invariants
    · fun (v : BitVec 64 × BitVec 64 × BitVec 64) m ((lo, hi, res) : Nat × Nat × Option Nat) =>
        v.1 ≐ₙ lo ∧ v.2.1 ≐ₙ hi ∧ PureRefinement v.2.2 res True Unrelated ∧ lo ≤ hi ∧ hi ≤ n ∧ a.size = n ∧
          n < 2 ^ 61 ∧ words 8 64 m.dmem A a.size = a.toList ∧ Mem.Mapped [(A, 8 * a.size)] m.dmem ∧
          Mem.Blocks.Disjoint [(A, 8 * a.size)] (Fr r₀ 0 0)
    · fun (v : BitVec 64 × BitVec 64 × BitVec 64) _ ((lo, hi, res) : Nat × Nat × Option Nat) =>
        v.1 ≐ₙ lo ∧ v.2.1 ≐ₙ hi ∧ PureRefinement v.2.2 res True IdxWord
    with finish

sym_simp_def bsearchArrays (key : BitVec 64) (n : Nat) (a : Array (BitVec 64)) :
    StateT Unit Demonic (Option Nat) from bsearchArrays₀ key n a
  using kraken [bsearchArrays₀, Nat.ble_eq, CondCode.cmp_l_eq_true,
    CondCode.cmp_le_eq_true]

/--
info: def Distillery.Kraken.bsearchArrays : BitVec 64 → Nat → Array (BitVec 64) → StateT Unit Demonic (Option Nat) :=
fun key n a => do
  let mut lo := 0
  let mut hi := n
  let mut res := none
  repeat'
    if hi ≤ lo then 
      res := none
      break
    else
      if a[lo + (hi - lo) / 2]!.toInt < key.toInt then 
        lo := lo + (hi - lo) / 2 + 1
      else
        if a[lo + (hi - lo) / 2]!.toInt ≤ key.toInt then 
          res := some (lo + (hi - lo) / 2)
          break
        else
          hi := lo + (hi - lo) / 2
  pure res
-/
#guard_msgs in
#print bsearchArrays

theorem bsearchArrays.refines (A key rax : BitVec 64) (r₀ : BitVec 64) (n : Nat) (a : Array (BitVec 64)) :
    ⦃fun s => A ≐ₐ a ∧ a.size = n ∧ n < 2 ^ 61 ∧ words 8 64 s.dmem A a.size = a.toList ∧
      Mem.Mapped [(A, 8 * a.size)] s.dmem ∧ Mem.Blocks.Disjoint [(A, 8 * a.size)] (Fr r₀ 0 0)⦄
      (bsearchFrame A (BitVec.ofNat 64 n) key rax r₀) ⪯[ofStateRepr (fun _ : FState => ())]
        (bsearchArrays key n a)
      ⦃fun v o _ => PureRefinement v o True IdxWord; estack⟨⟩⦄ :=
  bsearchArrays.synth_spec key n a ▸ bsearchArrays₀.synth_spec A key rax r₀ n a

end Distillery.Kraken
