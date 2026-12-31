import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.Tactic.Distill.Congr

/-!
# The specs of `get`, `set` and `modify`

Each concrete program runs in `StateT σc Demonic`, and `ofStateRepr view` relates its state to the
abstract state `view s`. The sections use a field of a structure, a component of a pair, two
components of a triple, the number of a word, and the identity as `view`.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)

namespace Distillery.StateSpecsTest

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_pair Prod.mk

/-! ## A field of a structure -/

structure S where
  x : Nat
  y : Nat

noncomputable def field : StateT S Demonic Nat := do
  let s ← get
  set { s with x := s.x + 1 }
  modify fun t => { t with x := t.x + t.x, y := 0 }
  return s.x

distill_def fieldA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ field ⪯[ofStateRepr S.x] fieldA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [field]

/--
info: def Distillery.StateSpecsTest.fieldA : StateT Nat Demonic Nat :=
do
  let i ← get
  set (i + 1)
  modify fun a => a + a
  pure i
-/
#guard_msgs in
#print fieldA

/-! ## A component of a pair

The run splits the state into the variables `a` and `b`, and the entry of the state relates `a` to
the abstract state. -/

noncomputable def comp : StateT (Nat × Nat) Demonic Nat := do
  let s ← get
  set (s.1 + 1, s.2)
  modify fun t => (t.1 + 2, t.1)
  let t ← get
  return t.1

distill_def compA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ comp ⪯[ofStateRepr Prod.fst] compA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [comp]

/--
info: def Distillery.StateSpecsTest.compA : StateT Nat Demonic Nat :=
do
  let i ← get
  set (i + 1)
  modify fun a => a + 2
  let i ← get
  pure i
-/
#guard_msgs in
#print compA

/-! ## A pair as the abstract state

At `modify`, the abstract function `?g` occurs at the pair of the variables `a` and `b`. The goal
`(b, a + b) = ?g (a, b)` gives `?g := fun x => (x.2, x.1 + x.2)`. -/

noncomputable def pair : StateT (Nat × Nat × Nat) Demonic Nat := do
  let s ← get
  set (s.2.2, 5, s.1)
  modify fun t => (t.2.2, 0, t.1 + t.2.2)
  return s.2.2

distill_def pairA : StateT (Nat × Nat) Demonic Nat from
  ⦃fun _ => True⦄ pair ⪯[ofStateRepr fun p => (p.1, p.2.2)] pairA
    ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [pair]

/--
info: def Distillery.StateSpecsTest.pairA : StateT (Nat × Nat) Demonic Nat :=
do
  let i ← get
  set (i.snd, i.fst)
  modify fun a => (a.snd, a.fst + a.snd)
  pure i.snd
-/
#guard_msgs in
#print pairA

/-! ## The number of a word

The rule of `+` relates the number of a sum of words to the sum of the numbers. -/

@[local distill_pure] theorem abs_toNat_add {a b : UInt64} {x y : Nat} {P₁ P₂ : Prop}
    (h₁ : PureRefinement a.toNat x P₁ Eq) (h₂ : PureRefinement b.toNat y P₂ Eq) :
    PureRefinement (a + b).toNat (x + y) (P₁ ∧ P₂ ∧ x + y < 2 ^ 64) Eq := by
  intro ⟨hP₁, hP₂, h⟩
  rw [UInt64.toNat_add, h₁ hP₁, h₂ hP₂, Nat.mod_eq_of_lt h]

noncomputable def word : StateT UInt64 Demonic Unit := do
  let s ← get
  set (s + 1)

distill_def wordA : StateT Nat Demonic Unit from
  ⦃fun s => s.toNat < 5⦄ word ⪯[ofStateRepr UInt64.toNat] wordA ⦃fun _ _ _ => True⦄
  using [word] with finish

/--
info: def Distillery.StateSpecsTest.wordA : StateT Nat Demonic Unit :=
do
  let i ← get
  set (i + 1)
-/
#guard_msgs in
#print wordA

/-! The guard `x + 1 < 2 ^ 64` of the abstraction follows from the precondition. -/

noncomputable def wordModify : StateT UInt64 Demonic Unit := modify fun s => s + 1

distill_def wordModifyA : StateT Nat Demonic Unit from
  ⦃fun s => s.toNat < 5⦄ wordModify ⪯[ofStateRepr UInt64.toNat] wordModifyA ⦃fun _ _ _ => True⦄
  using [wordModify] with finish

/--
info: def Distillery.StateSpecsTest.wordModifyA : StateT Nat Demonic Unit :=
modify fun a => a + 1
-/
#guard_msgs in
#print wordModifyA

/-! ## The identity -/

noncomputable def same : StateT (Nat × Nat) Demonic Nat := do
  let s ← get
  modify fun t => (t.2, t.1 + t.2)
  return s.1 + s.2

distill_def sameA : StateT (Nat × Nat) Demonic Nat from
  ⦃fun _ => True⦄ same ⪯[ofStateRepr id] sameA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [same]

/--
info: def Distillery.StateSpecsTest.sameA : StateT (Nat × Nat) Demonic Nat :=
do
  let i ← get
  modify fun a => (a.snd, a.fst + a.snd)
  pure (i.fst + i.snd)
-/
#guard_msgs in
#print sameA

end Distillery.StateSpecsTest
