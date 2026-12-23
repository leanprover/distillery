import Distillery.FixLoop.Basic
import Distillery.Demonic

open Std.WP Distillery

/-!
# The early-return spec of `FixLoop`

`vcgen` proves a triple about a `while'` loop whose body leaves the function by `return`. The
program `find p n` returns the first `i < n` with `p i`, or `n` if no such `i` exists. The `do`
elaborator threads the loop value `(none, i)` of type `Option Nat × Nat` through the loop and
matches on the first component after the loop. `Spec.forIn_fixLoop_earlyReturn` takes the invariant
over the counter `i : Nat` alone, so the invariant `i ≤ n` below has the type `Bool → Nat → Prop`.
-/

set_option experimental.vcgen true

namespace DistilleryTests.FixLoopSpec

noncomputable def find (p : Nat → Bool) (n : Nat) : Demonic Nat := do
  let mut i := 0
  while' i < n do
    if p i then return i
    i := i + 1
  return n

example (p : Nat → Bool) (n : Nat) : ⦃True⦄ find p n ⦃fun r => r ≤ n ∧ (r < n → p r)⦄ := by
  vcgen [find]
    invariants
    · WhileInvariant.mk fun (_ : Bool) (i : Nat) => i ≤ n
    · Variant.ofMeasure fun (s : Option Nat × Nat) => n - s.2
    with finish

end DistilleryTests.FixLoopSpec
