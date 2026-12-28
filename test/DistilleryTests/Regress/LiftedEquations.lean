import Distillery.Demonic
import Distillery.Tactic.Distill.Congr

/-!
# Lifted equations substitute, binder equations stay

The deviation `D13` substitutes the equation `x = t` of a lifted precondition into the goal, and
keeps the equation `x = t` of a binder of a postcondition as a hypothesis.

In `split`, the precondition `⌜bc = ba⌝` becomes the hypothesis `bc = ba`, and the engine rewrites
`bc` to `ba` in the goal. The concrete and the abstract `if` then have the same condition `ba < n`,
and the two-sided split applies. Without the substitution, the split rule fails on `bc < n` and
`ba < n`.

In `progA`, the postcondition of `RefSpec.pure_Demonic` for `pure 7` binds `a`, the equation
`7 = a` and the entry `PureRefinement a x True Eq`. The engine substitutes only a variable on the
left side of an equation, so `a` stays, and the value solver abstracts `a + 1` by that entry to
`x + 1`.
-/

open Std.WP Lean.Order Distillery

namespace LiftedEquationsTest

@[distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[distill_pure low] theorem abs_refl {c : Nat} : PureRefinement c c True Eq := fun _ => rfl

example (n bc ba : Nat) : ⦃(⌜bc = ba⌝ : Prop)⦄
    (if bc < n then pure 1 else pure 2 : Demonic Nat) ⪯[Concretization.id]
    (if ba < n then pure 1 else pure 2 : Demonic Nat) ⦃(⌜· = ·⌝)⦄ := by
  distill

def prog : Demonic Nat := do let a ← pure 7; pure (a + 1)

distill_def progA : Demonic Nat from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progA ⦃(⌜· = ·⌝)⦄ using [prog]

/--
info: def LiftedEquationsTest.progA : Demonic Nat :=
do
  let x ←
    do
      Demonic.assert True
      pure 7
  Demonic.assert True
  pure (x + 1)
-/
#guard_msgs in
#print progA

end LiftedEquationsTest
