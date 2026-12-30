import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab

/-!
# The variables of an abstract loop from the pattern of an invariant

The body of the concrete loop reads its loop value `c` by `c.1` and `c.2`, without names. The pattern
`(i, s, o)` of the invariant names the components of the abstract loop value `a`. The abstract body
binds the reads of `a` by these names, and the abstract loop prints with `let mut i`, `let mut s` and
`let mut o`.

Without a pattern, `plainA` has the one variable `a`. In `argsA`, the pair `(x, y)` consists of
arguments of the abstract program, and the program binds no reads of it.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace InvariantNamesTest

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_pair Prod.mk

noncomputable def prog (n : Nat) : BlockM CS Nat :=
  forIn FixLoop.mk (0, 0, 1) (fun _ p =>
    if p.1 = n then pure (.done p)
    else setC 7 >>= fun _ => pure (.yield (p.1 + 1, p.2.1 + p.1, p.2.2))) >>= fun p =>
  setC 8 >>= fun _ => pure p.2.1

distill_def progA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]
  invariants
  · fun _ (c : Nat × Nat × Nat) ((i, s, o) : Nat × Nat × Nat) _ =>
      PureRefinement c (i, s, o) True Eq

/--
info: def InvariantNamesTest.progA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut i := 0
  let mut s := 0
  let mut o := 1
  repeat'
    if i = n then 
      break
    else
      modifyIf (fun x => True) fun x => 7
      s := s + i
      i := i + 1
  modifyIf (fun x => True) fun x => 8
  pure s
-/
#guard_msgs in
#print progA

distill_def plainA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] plainA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]
  invariants
  · fun _ (c : Nat × Nat × Nat) (a : Nat × Nat × Nat) _ => PureRefinement c a True Eq

/--
info: def InvariantNamesTest.plainA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut a := (0, 0, 1)
  repeat'
    if a.fst = n then 
      break
    else
      modifyIf (fun x => True) fun x => 7
      a := (a.fst + 1, a.snd.fst + a.fst, a.snd.snd)
  modifyIf (fun x => True) fun x => 8
  pure a.snd.fst
-/
#guard_msgs in
#print plainA

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] (progA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold progA
  distill [prog]
    invariants
    · fun _ (c : Nat × Nat × Nat) ((i, s, o) : Nat × Nat × Nat) _ =>
        PureRefinement c (i, s, o) True Eq

attribute [local distill_pure low] PureRefinement.refl

noncomputable def args (x y : Nat) : BlockM CS Nat :=
  pure (x, y) >>= fun p => if p.1 = 3 then setC 7 >>= fun _ => pure p.2 else pure p.1

distill_def argsA (x y : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (args x y) ⪯[ofStateRepr view] argsA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [args]

/--
info: def InvariantNamesTest.argsA : Nat → Nat → BlockM (BitVec 64) Nat :=
fun x y => do
  let a ← pure (x, y)
  if a.fst = 3 then do
      modifyIf (fun x => True) fun x => 7
      pure a.snd
    else pure a.fst
-/
#guard_msgs in
#print argsA

end InvariantNamesTest
