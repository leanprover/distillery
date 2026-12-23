import DistilleryTests.Setup.Blocks

/-!
# Errors of a postponed hole

The cells of `ks` have the closed key `1` and the open key `k`. The run postpones the hole `?F` at
the key `1`. The goal of the second cell reaches `?F` at the argument `(k, setC 6).fst`, which
`reduceHead` reduces to the free variable `k`. So that goal fills `?F` by `?F k := set 6`. The check
at the key `1` compares `set 6` with the cell `set 5`, and the run fails with the error of the spec
of the concrete program at the key `1`.

The cells of `kn` have the keys `1` and `k + 1`. The goal of the second cell reaches `?F` at the
argument `k + 1`, which is no free variable, so no goal fills `?F` at it, and the run fails with an
error.

The cells of `ku` have the keys `some "a"` and `some "b"`. The simp set of the run has no entry
`Option.some.injEq`, so it leaves the test `some "b" = some "a"` open, and the run fails with an
error.

The test pins the deviation "synthesis holes in their context" (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PostponedKeyError

/--
error: No spec applicable to the program at the key [1] of a postponed hole: the abstract program does not match.
The program:
  (1, setC 5).snd
The abstract program of the hole at the key:
  modifyIf (fun x => True) fun x => 6
The abstract program that the goal at the key synthesizes:
  modifyIf (fun x => True) fun x => 5
-/
#guard_msgs in
distill_def ks (k : Nat) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, setC 5), (k, setC 6)]) ⪯[ofStateRepr view] ks
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_cells (I := fun _ => True)] with finish

/--
error: distill: the run postpones a hole at closed keys, and a goal reaches the hole at the open arguments [k + 1]
-/
#guard_msgs in
distill_def kn (k : Nat) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, setC 5), (k + 1, setC 6)]) ⪯[ofStateRepr view] kn
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_cells (I := fun _ => True)] with finish

/--
error: distill: the simp set of the run does not decide whether the key [some "b"] of a postponed hole is the key [some "a"]:
  some "b" = some "a"
-/
#guard_msgs in
distill_def ku : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(some "a", setC 5), (some "b", setC 6)]) ⪯[ofStateRepr view] ku
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_cells (I := fun _ => True)] with finish

end Distillery.Blocks.PostponedKeyError
