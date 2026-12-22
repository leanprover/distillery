import DistilleryTests.Regress.Split

/-!
# A `have` of a structure value of two variables

The program `prog` binds `p := ⟨s, v⟩ : MProd Nat Nat`, where `s` is the state that `get` reads and
`v` is the argument. A constructor application of a structure with duplicable fields is
duplicable, so the run substitutes `⟨s, v⟩` for `p` as it substitutes a variable, and the abstract
program has no binding of `p`. The test pins the deviation "synthesis holes in their context" of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery SplitTest

namespace StructReadTest

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_mk MProd.mk

def prog (v : Nat) : SM Nat Unit := do
  let s ← get
  have p := MProd.mk s v
  set (p.fst + p.snd)

distill_def progA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (prog v) ⪯[γ Nat] progA ⦃fun _ _ _ => True⦄
  using [prog]

/--
info: def StructReadTest.progA : Nat → SM Nat Unit :=
fun v => do
  let x ← get
  set (x + v)
-/
#guard_msgs in
#print progA

end StructReadTest
