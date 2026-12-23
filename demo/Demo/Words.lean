import Demo.Instr

/-!
# Arrays of words in the data memory

`words w b m p n` is the list of the first `n` words of `w` bytes of the array at `p`, each read as a
`b`-bit vector.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken

namespace Distillery.Kraken

/-! ## Arrays of words -/

/-- The address of the `w`-byte word at index `k` of the array at `p`. -/
def cell (w : Nat) (p : BitVec 64) (k : Nat) : BitVec 64 := p + BitVec.ofNat 64 k * BitVec.ofNat 64 w

/-- The `w`-byte word at index `k` of the array at `p`, as a `b`-bit vector. -/
def word (w b : Nat) (m : DataMem) (p : BitVec 64) (k : Nat) : BitVec b :=
  BitVec.ofInt b (Mem.loadInt m (cell w p k) w).get!

/-- The first `n` words of `w` bytes of the array at `p`. -/
def words (w b : Nat) (m : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec b) :=
  List.ofFn fun k : Fin n => word w b m p k

theorem toNat_offset {w k : Nat} (hw : w ≤ 8) (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k * BitVec.ofNat 64 w).toNat = w * k := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : w * k < 2 ^ 64 := by
    calc w * k ≤ 8 * k := Nat.mul_le_mul_right k hw
      _ < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt this]

theorem cell_inside {w : Nat} {p : BitVec 64} {k n : Nat} (hw : w ≤ 8) (hk : k < n) (hn : n < 2 ^ 61) :
    Mem.Blocks.Inside (cell w p k) w [(p, w * n)] :=
  Mem.Blocks.Inside.base_add (by
    rw [toNat_offset hw (by omega)]
    have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this
    omega)

theorem cell_disjoint {w : Nat} {p : BitVec 64} {j k n : Nat} (hw : w ≤ 8) (hj : j < n) (hk : k < n)
    (hjk : j ≠ k) (hn : n < 2 ^ 61) : Mem.Blocks.Disjoint [(cell w p j, w)] [(cell w p k, w)] := by
  have hsub : ∀ x y : BitVec 64, p + x - (p + y) = x - y := fun x y => by grind
  unfold cell
  have hjw := toNat_offset (w := w) (k := j) hw (by omega)
  have hkw := toNat_offset (w := w) (k := k) hw (by omega)
  have h1 : w * j < 2 ^ 64 := by
    calc w * j ≤ 8 * j := Nat.mul_le_mul_right j hw
      _ < 2 ^ 64 := by omega
  have h2 : w * k < 2 ^ 64 := by
    calc w * k ≤ 8 * k := Nat.mul_le_mul_right k hw
      _ < 2 ^ 64 := by omega
  have h1' : w * j + w ≤ 2 ^ 64 := by
    rw [← Nat.mul_succ]
    calc w * j.succ ≤ 8 * j.succ := Nat.mul_le_mul_right _ hw
      _ ≤ 2 ^ 64 := by omega
  have h2' : w * k + w ≤ 2 ^ 64 := by
    rw [← Nat.mul_succ]
    calc w * k.succ ≤ 8 * k.succ := Nat.mul_le_mul_right _ hw
      _ ≤ 2 ^ 64 := by omega
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · have : w * j + w ≤ w * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w h
    refine Mem.Blocks.Disjoint.of_sub ?_ ?_ <;> rw [hsub, BitVec.toNat_sub, hjw, hkw] <;> omega
  · have : w * k + w ≤ w * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w h
    refine Mem.Blocks.Disjoint.of_sub ?_ ?_ <;> rw [hsub, BitVec.toNat_sub, hjw, hkw] <;> omega

end Distillery.Kraken
