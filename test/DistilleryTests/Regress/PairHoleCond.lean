import DistilleryTests.Setup.Blocks
import Distillery.Refinement.Lockstep

/-!
# A condition on a component of a pair loop value at the start of the body

The concrete loop value is the pair `(i, s)`, and the abstract loop value is a pair as well. The
invariant splits both pairs, so the abstract body is the hole `?fa (a, b)` with the entries
`PureRefinement i a True Eq` and `PureRefinement s b True Eq`. The body starts with the test
`i = n`, and the abstract body tests `a = n`.

The bug: `outsideHole?` took only the arguments `xs` of the hole `?h xs` that are free variables
as inside of the hole. The argument `(a, b)` is no variable, so the condition `a = n` was outside
of the hole of the `if`, the run did not abstract the condition `i = n`, and the abstract program
mentioned `i`. Now the context of the hole also holds the variables that `patternHole?` reads off a
structure argument, here `a` and `b`. With a step before the `if`, the bind fills the hole first,
and the run met no such hole. The test pins the deviation "synthesis holes in their context" of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PairHoleCond

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_pair Prod.mk

noncomputable def prog (n : Nat) : BlockM CS (Nat × Nat) :=
  forIn FixLoop.mk (0, 0) fun _ p =>
    if p.1 = n then pure (ForInStep.done p) else pure (ForInStep.yield (p.1 + 1, p.2 + p.1))

distill_def progA (n : Nat) : BlockM (BitVec 64) (Nat × Nat) from
  ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog, RefSpec.ofStateRepr.forIn_fixLoop_ExceptT
    (fun (c : Nat × Nat) (_ : CS) (a : Nat × Nat) => match c, a with
      | (i, s), (j, t) => PureRefinement i j True Eq ∧ PureRefinement s t True Eq) (0, 0) (0, 0)]

/--
info: def Distillery.Blocks.PairHoleCond.progA : Nat → BlockM (BitVec 64) (Nat × Nat) :=
fun n =>
  forIn { } (0, 0) fun x a =>
    if a.fst = n then pure (ForInStep.done (a.fst, a.snd)) else pure (ForInStep.yield (a.fst + 1, a.snd + a.fst))
-/
#guard_msgs in
#print progA

end Distillery.Blocks.PairHoleCond
