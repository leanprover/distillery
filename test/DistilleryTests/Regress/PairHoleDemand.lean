import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab

/-!
# The components of a pair hole

The abstract value of a loop with two variables is a hole `?a : Nat × Nat`. The invariant of `projA` relates
its components by `a.1` and `a.2`, and the hole becomes `(?x, ?y)` at the goal for `a.1`. The invariant of
`tailA` has the pattern `(i, q)` with a pair `q`. The hole becomes `(?x, ?q)`, and `?q` stays one hole.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PairHoleDemand

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_pair Prod.mk

noncomputable def sum (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  while' i < n do
    s := s + i
    i := i + 1
  return s

distill_def projA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (sum n) ⪯[ofStateRepr view] projA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [sum]
  invariants
  · fun _ c (a : Nat × Nat) _ => PureRefinement c.1 a.1 True Eq ∧ PureRefinement c.2 a.2 True Eq
  with finish

/--
info: def Distillery.Blocks.PairHoleDemand.projA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut i := 0
  let mut s := 0
  while' i < n do
    s := s + i
    i := i + 1
  pure s
-/
#guard_msgs in
#print projA

noncomputable def tail (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut q := (0, 1)
  while' i < n do
    q := (q.2, i)
    i := i + 1
  return q.2 + i

distill_def tailA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (tail n) ⪯[ofStateRepr view] tailA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [tail]
  invariants
  · fun _ c ((i, q) : Nat × (Nat × Nat)) _ => PureRefinement c (i, q) True Eq
  with finish

/--
info: def Distillery.Blocks.PairHoleDemand.tailA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut i := 0
  let mut q := (0, 1)
  repeat'
    i := i
    q := q
    if i < n then 
      q := (q.snd, i)
      i := i + 1
    else
      break
  have i : Nat := i
  have q : Nat × Nat := q
  pure (q.snd + i)
-/
#guard_msgs in
#print tailA

end Distillery.Blocks.PairHoleDemand
