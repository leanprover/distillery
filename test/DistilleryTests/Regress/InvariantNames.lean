import DistilleryTests.Setup.Blocks
import Distillery.FixLoop.Delab

/-!
# The variables of an abstract loop from the pattern of an invariant

The body of the concrete loop reads its loop value `c` by `c.1` and `c.2`, without names. The spec
`forIn_inv` takes an invariant `R` and states `binderNameHint a (R c t)`, so the pattern of
`fun c t (i, o) => …` names the components of the abstract loop value `a`. The solution of the hole
`?fa (i, o)` binds the reads by these names, and the abstract loop prints with `let mut i` and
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

@[spec_invariant_type, simp, grind =] def Inv (βc βa : Type) := βc → CS → βa → Prop

theorem forIn_inv {βc βa γc γa : Type} (R : Inv βc βa) (cinit : βc) (ainit : βa)
    {fc : Unit → βc → BlockM CS (ForInStep βc)} {fa : βa → BlockM (BitVec 64) (ForInStep βa)}
    {kc : βc → BlockM CS γc} {ka : βa → BlockM (BitVec 64) γa} {Q : γc → γa → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    (hbody : ∀ c a, (fun t => binderNameHint a (R c t) (R c t a)) ⊑
      wrp (ofStateRepr view) (fc () c) (fa a)
        (fun rc ra t => match rc with
          | .yield c' => ∃ a', R c' t a' ∧ ra = .yield a'
          | .done c' => ∃ a', R c' t a' ∧ ra = .done a') E)
    (hk : ∀ c a, (fun t => binderNameHint a (R c t) (R c t a)) ⊑
      wrp (ofStateRepr view) (kc c) (ka a) Q E) :
    ⦃fun t => R cinit t ainit⦄ (forIn FixLoop.mk cinit fc >>= kc) ⪯[ofStateRepr view]
      ((forIn FixLoop.mk ainit fun _ p => fa p) >>= ka) ⦃Q; E⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  refine Refinement.bind (Refinement.forIn_fixLoop (fa := fun _ a => fa a) (fun c a t => R c t a)
    (Q := fun c a t => R c t a) fun c a =>
      ⟨PartialOrder.rel_trans (hbody c a) (wrp_mono_post fun rc ra t h => ?_)⟩) fun c a => ⟨hk c a⟩
  cases rc <;> cases ra <;> obtain ⟨_, h, he⟩ := h <;> cases he <;> exact h

noncomputable def prog (n : Nat) : BlockM CS Nat :=
  forIn FixLoop.mk (0, 0, 1) (fun _ p =>
    if p.1 = n then pure (.done p)
    else setC 7 >>= fun _ => pure (.yield (p.1 + 1, p.2.1 + p.1, p.2.2))) >>= fun p =>
  setC 8 >>= fun _ => pure p.2.1

distill_def progA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog, forIn_inv _ _ (_, _, _)]
  invariants
  · fun (c : Nat × Nat × Nat) (_ : CS) ((i, s, o) : Nat × Nat × Nat) =>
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
  using [prog, forIn_inv _ _ (_, _, _)]
  invariants
  · fun (c : Nat × Nat × Nat) (_ : CS) (a : Nat × Nat × Nat) => PureRefinement c a True Eq

/--
info: def InvariantNamesTest.plainA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut a := (0, 0, 1)
  repeat'
    if a.fst = n then 
      a := (a.fst, a.snd.fst, a.snd.snd)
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
  distill [prog, forIn_inv _ _ _]
    invariants
    · fun (c : Nat × Nat × Nat) (_ : CS) ((i, s, o) : Nat × Nat × Nat) =>
        PureRefinement c (i, s, o) True Eq

@[local distill_pure low] theorem abs_any {α : Type} {c : α} : PureRefinement c c True Eq :=
  fun _ => rfl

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
