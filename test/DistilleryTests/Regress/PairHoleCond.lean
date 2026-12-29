import DistilleryTests.Setup.Blocks

/-!
# A condition on a component of a pair at the start of a continuation

The call `fetch` returns the tuple `(i, s, o)`, and the continuation of the bind runs with the
variables `i`, `s` and `o` for the components. The abstract continuation is the hole
`?k (a, b, c)` with the entry `PureRefinement i a True Eq`. The continuation starts with the test
`i = n`, and the abstract continuation tests `a = n`.

The bug: `outsideHole?` took only the arguments `xs` of the hole `?h xs` that are free variables
as inside of the hole. The argument `(a, b, c)` is no variable, so the condition `a = n` was outside
of the hole of the `if`, the run did not abstract the condition `i = n`, and the abstract program
mentioned `i`. Now the context of the hole also holds the variables that `patternHole?` reads off a
structure argument, here `a`, `b` and `c`. With a step before the `if`, the bind fills the hole first,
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

noncomputable def fetch : BlockM CS (Nat × Nat × Nat) :=
  setC 7 >>= fun _ => pure (0, 0, 1)

distill_def fetchA : BlockM (BitVec 64) (Nat × Nat × Nat) from
  ⦃(⊤ : CS → Prop)⦄ fetch ⪯[ofStateRepr view] fetchA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [fetch]

noncomputable def prog (n : Nat) : BlockM CS Nat :=
  fetch >>= fun p => if p.1 = n then pure p.2.1 else pure (p.1 + 1)

distill_def progA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.PairHoleCond.progA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let a ← fetchA
  if a.fst = n then pure a.snd.fst else pure (a.fst + 1)
-/
#guard_msgs in
#print progA

end Distillery.Blocks.PairHoleCond
