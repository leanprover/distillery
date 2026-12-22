import DistilleryTests.Setup.Blocks
import Distillery.Refinement.Lockstep

/-!
# A read of a pair of loop variables

The `do` elaborator encodes the three mutable variables `i`, `s` and `o` of a loop as the loop value
`(i, s, o)`, and the body reads them by `have i := p.1; have __s := p.2; have s := __s.1;
have o := __s.2`. The invariant splits the concrete loop value into the variables `a`, `b` and `c`,
so the read `__s := p.2` is the pair `(b, c)` of two variables. A pair of duplicable terms is
duplicable, so the run substitutes `(b, c)` for `__s` as it substitutes a variable, and the
abstract body has no binding of `__s`. The test pins the deviation "synthesis holes in their
context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PairRead

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_pair Prod.mk

noncomputable def prog : BlockM CS Nat :=
  forIn FixLoop.mk ((0 : Nat), (0 : Nat), (1 : Nat)) (fun _ p =>
    have i := p.fst; have __s := p.snd; have s := __s.fst; have o := __s.snd
    setC 7 >>= fun _ =>
    have s := s + i; have o := o + s; have i := i + 1
    pure (ForInStep.yield (i, s, o))) >>= fun p =>
  have __s := p.snd
  have o := __s.snd
  pure o

distill_def progA : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog, RefSpec.ofStateRepr.forIn_fixLoop_bind_ExceptT _ _ _ (_, _, _)]
  invariants
  · fun (c : Nat × Nat × Nat) (_ : CS) (a : Nat × Nat × Nat) => match c, a with
    | (i, s, o), (j, t, p) => PureRefinement i j True Eq ∧ PureRefinement s t True Eq ∧
        PureRefinement o p True Eq
  · fun (c : Nat × Nat × Nat) (_ : CS) (a : Nat × Nat × Nat) => match c, a with
    | (i, s, o), (j, t, p) => PureRefinement i j True Eq ∧ PureRefinement s t True Eq ∧
        PureRefinement o p True Eq

/--
info: def Distillery.Blocks.PairRead.progA : BlockM (BitVec 64) Nat :=
do
  let a ←
    forIn { } (0, 0, 1) fun x a => do
        modifyIf (fun x => True) fun x => 7
        have s : Nat := a.snd.fst + a.fst
        have o : Nat := a.snd.snd + s
        have i : Nat := a.fst + 1
        pure (ForInStep.yield (i, s, o))
  pure a.snd.snd
-/
#guard_msgs in
#print progA

end Distillery.Blocks.PairRead
