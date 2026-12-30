import DistilleryTests.Setup.Blocks
import Distillery.FixLoop.Delab

/-!
# The mutable variables of an abstract loop

The loop value of a loop with several mutable variables is a tuple `c`, and the body starts with
`have i := c.1; have s := c.2`. `distill` keeps `c` as one variable, with the entries
`PureRefinement c.1 a.1 True R` and `PureRefinement c.2 a.2 True S`, so the abstract body starts with
`have i := a.1; have s := a.2` and prints with one `let mut` for each variable. In `wordA`, the
relation of `i : BitVec 64` and `i : Nat` is `Low`, and the relation of the two `s : Nat` is `Eq`.

The last section gives the abstract program: an output of `distill_def`, a `do` block, a program with
projections and a program that matches on the loop value.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace LoopVarsTest

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_not Not
@[local distill_pure] distill_congr abs_some (Option.some · : Nat → Option Nat)

section
@[local distill_pure] distill_congr abs_pair Prod.mk

local macro "distill_loop " nm:ident "from " p:ident : command => do
  let lem ← `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(distill_def $nm (n : Nat) : BlockM (BitVec 64) Nat from
      ⦃(⊤ : CS → Prop)⦄ ($p n) ⪯[ofStateRepr view] $nm
        ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
      using [$lem]
      invariants
      · fun _ c a _ => PureRefinement c a True Eq)

/-! ## Three variables -/

noncomputable def three (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  let mut o := 1
  while' i ≠ n do
    setC 7
    s := s + i
    o := o + s
    i := i + 1
  return o

distill_loop threeA from three

/--
info: def LoopVarsTest.threeA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut i := 0
  let mut s := 0
  let mut o := 1
  while' ¬i = n do
    modifyIf (fun x => True) fun x => 7
    s := s + i
    o := o + s
    i := i + 1
  pure o
-/
#guard_msgs in
#print threeA

/-! ## A variable that the body assigns and does not read -/

noncomputable def unread (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut l := 5
  let mut s := 0
  while' i ≠ n do
    setC 7
    l := i
    s := s + i
    i := i + 1
  return s + l

distill_loop unreadA from unread

/--
info: def LoopVarsTest.unreadA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut i := 0
  let mut l := 5
  let mut s := 0
  while' ¬i = n do
    modifyIf (fun x => True) fun x => 7
    s := s + i
    have i_1 : Nat := i + 1
    l := i
    i := i_1
  pure (s + l)
-/
#guard_msgs in
#print unreadA

/-! ## A variable of a pair type -/

noncomputable def pairVar (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut q := (0, 1)
  while' i ≠ n do
    setC 7
    q := (q.2, q.1 + i)
    i := i + 1
  return q.1

distill_loop pairVarA from pairVar

/--
info: def LoopVarsTest.pairVarA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut i := 0
  let mut q := (0, 1)
  while' ¬i = n do
    modifyIf (fun x => True) fun x => 7
    q := (q.snd, q.fst + i)
    i := i + 1
  pure q.fst
-/
#guard_msgs in
#print pairVarA

/-! ## A join point in the body -/

noncomputable def join (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  while' i ≠ n do
    if s < 3 then
      setC 7
      s := s + i
    else
      s := s + 1
    setC 8
    i := i + 1
  return s

distill_loop joinA from join

/--
info: def LoopVarsTest.joinA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let a ←
    forIn { } (0, 0) fun x a =>
        have i := a.fst;
        have s := a.snd;
        if ¬i = n then
          have __do_jp := fun x x_1 => do
            modifyIf (fun x => True) fun x => 8
            have i : Nat := i + 1
            pure (ForInStep.yield (i, x_1));
          if s < 3 then do
            modifyIf (fun x => True) fun x => 7
            have s : Nat := s + i
            __do_jp PUnit.unit s
          else
            have s := s + 1;
            __do_jp PUnit.unit s
        else pure (ForInStep.done (i, s))
  have s : Nat := a.snd
  pure s
-/
#guard_msgs in
#print joinA

/-! ## Nested loops with the same variable names

`let mut i` of the inner loop cannot shadow `let mut i` of the outer loop, so the outer loop prints
as a `forIn`. -/

noncomputable def inner (k n : Nat) : BlockM CS Nat := do
  let mut i := k
  let mut s := 0
  while' i ≠ n do
    setC 7
    s := s + i
    i := i + 1
  return s

noncomputable def nested (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  while' i ≠ n do
    let r ← inner i n
    s := s + r
    i := i + 1
  return s

distill_def nestedA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (nested n) ⪯[ofStateRepr view] nestedA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [nested, inner]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def LoopVarsTest.nestedA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let a ←
    forIn { } (0, 0) fun x a =>
        have i := a.fst;
        have s := a.snd;
        if ¬i = n then do
          let s_1 ←
            do
              let mut i := i
              let mut s := 0
              while' ¬i = n do
                modifyIf (fun x => True) fun x => 7
                s := s + i
                i := i + 1
              pure s
          have s : Nat := s + s_1
          have i : Nat := i + 1
          pure (ForInStep.yield (i, s))
        else pure (ForInStep.done (i, s))
  have s : Nat := a.snd
  pure s
-/
#guard_msgs in
#print nestedA

/-! ## A program that matches on the loop value

The `match` on the variable `c` reduces by the η rule of pairs to its alternative at `c.1`, `c.2.1`
and `c.2.2`. -/

noncomputable def matchVar (n : Nat) : BlockM CS Nat :=
  forIn FixLoop.mk (0, 0, 1) (fun _ p => match p with
    | (i, s, o) => if ¬ i = n then setC 7 >>= fun _ => pure (.yield (i + 1, s + i, o + s))
      else pure (.done (i, s, o))) >>= fun p => pure p.2.1

distill_loop matchVarA from matchVar

/--
info: def LoopVarsTest.matchVarA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut p := (0, 0, 1)
  repeat'
    if ¬p.fst = n then 
      modifyIf (fun x => True) fun x => 7
      p := (p.fst + 1, p.snd.fst + p.fst, p.snd.snd + p.snd.fst)
    else
      p := (p.fst, p.snd.fst, p.snd.snd)
      break
  pure p.snd.fst
-/
#guard_msgs in
#print matchVarA

noncomputable def pairPattern (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut q := (0, 1)
  while' i ≠ n do
    setC 7
    let (x, y) := q
    q := (y, x + i)
    i := i + 1
  return q.1

distill_loop pairPatternA from pairPattern

/-! ## An early return -/

noncomputable def early (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  while' i ≠ n do
    if s < 3 then return i
    setC 7
    s := s + i
    i := i + 1
  return s

distill_loop earlyA from early

/-! ## A given abstract program -/

noncomputable def two (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  while' i ≠ n do
    setC 7
    s := s + i
    i := i + 1
  return s

distill_loop twoA from two

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (two n) ⪯[ofStateRepr view] (twoA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold twoA
  distill [two]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (join n) ⪯[ofStateRepr view] (joinA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold joinA
  distill [join]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (three n) ⪯[ofStateRepr view] (threeA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold threeA
  distill [three]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

noncomputable def twoDo (n : Nat) : BlockM (BitVec 64) Nat := do
  let mut i := 0
  let mut s := 0
  while' ¬ i = n do
    modifyIf (fun _ => True) fun _ => 7
    s := s + i
    i := i + 1
  return s

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (two n) ⪯[ofStateRepr view] (twoDo n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold twoDo
  distill [two]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

noncomputable def twoProj (n : Nat) : BlockM (BitVec 64) Nat :=
  forIn FixLoop.mk (0, 0) (fun _ p => if ¬ p.1 = n then do
      modifyIf (fun _ => True) fun _ => 7
      pure (.yield (p.1 + 1, p.2 + p.1))
    else pure (.done (p.1, p.2))) >>= fun p => pure p.2

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (two n) ⪯[ofStateRepr view] (twoProj n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold twoProj
  distill [two]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

noncomputable def twoMatch (n : Nat) : BlockM (BitVec 64) Nat :=
  forIn FixLoop.mk (0, 0) (fun _ p => match p with
    | (i, s) => if ¬ i = n then do
        modifyIf (fun _ => True) fun _ => 7
        pure (.yield (i + 1, s + i))
      else pure (.done (i, s))) >>= fun p => pure p.2

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (two n) ⪯[ofStateRepr view] (twoMatch n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold twoMatch
  distill [two]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (matchVar n) ⪯[ofStateRepr view] (matchVarA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold matchVarA
  distill [matchVar]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (pairPattern n) ⪯[ofStateRepr view] (pairPatternA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold pairPatternA
  distill [pairPattern]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

noncomputable def threeMatch (n : Nat) : BlockM (BitVec 64) Nat :=
  forIn FixLoop.mk (0, 0, 1) (fun _ p => match p with
    | (i, s, o) => if ¬ i = n then do
        modifyIf (fun _ => True) fun _ => 7
        pure (.yield (i + 1, s + i, o + (s + i)))
      else pure (.done (i, s, o))) >>= fun p => pure p.2.2

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (three n) ⪯[ofStateRepr view] (threeMatch n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold threeMatch
  distill [three]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

/-! The programs return the loop value as `p` and as `(p.1, p.2)`. -/

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (early n) ⪯[ofStateRepr view] (earlyA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold earlyA
  distill [early]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

noncomputable def twoWhole (n : Nat) : BlockM (BitVec 64) Nat :=
  forIn FixLoop.mk (0, 0) (fun _ p => if ¬ p.1 = n then do
      modifyIf (fun _ => True) fun _ => 7
      pure (.yield (p.1 + 1, p.2 + p.1))
    else pure (.done p)) >>= fun p => pure p.2

example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (two n) ⪯[ofStateRepr view] (twoWhole n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold twoWhole
  distill [two]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

/-! No rule abstracts `Nat.log2`, and the error names the term. -/

noncomputable def noRule (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  let mut s := 0
  while' i ≠ n do
    setC 7
    s := Nat.log2 i
    i := i + 1
  return s

/--
error: distill: no `@[distill_pure]` rule abstracts
  i✝.log2
-/
#guard_msgs in
example (n : Nat) : ⦃(⊤ : CS → Prop)⦄ (noRule n) ⪯[ofStateRepr view] (twoA n)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold twoA
  distill [noRule]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

end

/-! ## A relation for each variable -/

section
attribute [local distill_pure] PureRefinement.prod_mk

def Low (b : BitVec 64) (n : Nat) : Prop := b.toNat = n

@[local distill_pure] theorem low_ofNat {n : Nat} :
    PureRefinement (BitVec.ofNat 64 n) (n % 2 ^ 64) True Low := fun _ => by simp [Low]

@[local distill_pure] theorem low_one : PureRefinement (1 : BitVec 64) 1 True Low := fun _ => rfl

@[local distill_pure] theorem low_add {c d : BitVec 64} {a b : Nat} {P P' : Prop}
    (h : PureRefinement c a P Low) (h' : PureRefinement d b P' Low) :
    PureRefinement (c + d) ((a + b) % 2 ^ 64) (P ∧ P') Low := fun ⟨p, p'⟩ => by
  cases h p; cases h' p'; simp [Low]

@[local distill_pure] theorem low_eq {c d : BitVec 64} {a b : Nat} {P P' : Prop}
    (h : PureRefinement c a P Low) (h' : PureRefinement d b P' Low) :
    PureRefinement (c = d) (a = b) (P ∧ P') Eq := fun ⟨p, p'⟩ => by
  cases h p; cases h' p'; exact propext BitVec.toNat_inj.symm

noncomputable def word (n : BitVec 64) : BlockM CS Nat := do
  let mut i := 0#64
  let mut s := 0
  while' i ≠ n do
    setC 7
    s := s + 2
    i := i + 1
  return s

distill_def wordA (n : BitVec 64) (m : Nat) : BlockM (BitVec 64) Nat from
  ⦃fun _ : CS => PureRefinement n m True Low⦄ (word n) ⪯[ofStateRepr view] wordA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [word]
  invariants
  · fun _ c a _ => PureRefinement c a True (ProdRel Low Eq)

/--
info: def LoopVarsTest.wordA : Nat → BlockM (BitVec 64) Nat :=
fun m => do
  let mut i := 0 % 2 ^ 64
  let mut s := 0
  while' ¬i = m do
    modifyIf (fun x => True) fun x => 7
    s := s + 2
    i := (i + 1) % 2 ^ 64
  pure s
-/
#guard_msgs in
#print wordA

example (n : BitVec 64) (m : Nat) : ⦃fun _ : CS => PureRefinement n m True Low⦄ (word n)
    ⪯[ofStateRepr view] (wordA m)
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold wordA
  distill [word]
    invariants
    · fun _ c a _ => PureRefinement c a True (ProdRel Low Eq)

end

end LoopVarsTest
