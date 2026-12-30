import DistilleryTests.Setup.Blocks

/-!
# A read of the components of a pair

The call `fetch` returns a tuple `p`, and the continuation reads it by `have i := p.1;
have __s := p.2; have s := __s.1; have o := __s.2`. The continuation of a bind runs with the
variables `a`, `b` and `c` for the components of `p`, so the read `__s := p.2` is the pair `(b, c)`
of two variables. A pair of duplicable terms is duplicable, so the run substitutes `(b, c)` for
`__s` as it substitutes a variable, and the abstract program has no binding of `__s`. The test pins
the deviation "synthesis holes in their context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PairRead

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_pair Prod.mk

noncomputable def fetch : BlockM CS (Nat × Nat × Nat) :=
  setC 7 >>= fun _ => pure (0, 0, 1)

distill_def fetchA : BlockM (BitVec 64) (Nat × Nat × Nat) from
  ⦃(⊤ : CS → Prop)⦄ fetch ⪯[ofStateRepr view] fetchA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [fetch]

noncomputable def prog : BlockM CS Nat :=
  fetch >>= fun p =>
    have i := p.fst; have __s := p.snd; have s := __s.fst; have o := __s.snd
    setC 7 >>= fun _ =>
    have s := s + i; have o := o + s
    pure o

distill_def progA : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.PairRead.progA : BlockM (BitVec 64) Nat :=
do
  let a ← fetchA
  have i : Nat := a.fst
  have __s : Nat × Nat := a.snd
  have s : Nat := __s.fst
  have o : Nat := __s.snd
  modifyIf (fun x => True) fun x => 7
  have s : Nat := s + i
  have o : Nat := o + s
  pure o
-/
#guard_msgs in
#print progA

end Distillery.Blocks.PairRead
