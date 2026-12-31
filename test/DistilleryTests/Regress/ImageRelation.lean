import Distillery.Demonic
import Distillery.Tactic.Distill.Command
import Distillery.Tactic.Distill.Congr

/-!
# Entries under the relation of a function

The hypothesis `PureRefinement s n True (S.x · = ·)` relates the field `s.x` to `n`. The run rewrites it to
`PureRefinement s.x n True Eq` by `PureRefinement.comp_eq`, so the read `s.x` abstracts to `n`.
-/

open Std.WP Lean.Order Distillery

namespace ImageRelationTest

@[local distill_pure low] theorem abs_nat {c : Nat} : PureRefinement c c True Eq := .refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

structure S where
  x : Nat
  y : Nat

noncomputable def read (s : S) : Demonic Nat := pure (s.x + 1)

def readA (s : S) (n : Nat) (h : PureRefinement s n True (S.x · = ·)) : { p : Demonic Nat //
    ⦃True⦄ (read s) ⪯[Concretization.id] p ⦃fun a b => PureRefinement a b True Eq⦄ } := by
  apply Subtype.mk
  distill [read]

example (s : S) (n : Nat) (h : PureRefinement s n True (S.x · = ·)) :
    (readA s n h).1 = (do Demonic.assert True; pure (n + 1)) := rfl

/-! The relation of the word `3` is open, and no rule abstracts a word. The error names `3`. -/

noncomputable def word : Demonic Nat := do let _ ← pure (3 : UInt64); pure 7

/--
error: distill: no `@[distill_pure]` rule abstracts
  3
-/
#guard_msgs in
distill_def wordA : Demonic Nat from
  ⦃True⦄ word ⪯[Concretization.id] wordA ⦃fun a b => PureRefinement a b True Eq⦄ using [word]

end ImageRelationTest
