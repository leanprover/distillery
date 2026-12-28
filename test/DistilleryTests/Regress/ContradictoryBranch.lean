import Distillery.Demonic
import Distillery.Tactic.Distill.Command

/-!
# A branch with contradictory hypotheses

In `prog`, the `none` arm has the hypotheses `some 3 = c`, `c = x` and `x = none`. The step
`with finish` closes its goal by this contradiction. The run distills the arm as dead code, so the
abstract program keeps both arms. In `nested`, the dead `none` arm contains another match, and the
run distills both arms of that match.
-/

open Std.WP Lean.Order Distillery

namespace ContradictoryBranchTest

@[distill_pure low] theorem abs_eq {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl

def prog : Demonic Nat := do
  let a ← pure (some 3)
  match a with | some v => pure v | none => pure 0

distill_def progA : Demonic Nat from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progA ⦃fun c a => c = a⦄
  using [prog] with finish

def nested : Demonic Nat := do
  let a ← pure (some 3)
  let b ← pure (some 4)
  match a with
  | some v => pure v
  | none => match b with | some w => pure w | none => pure 1

distill_def nestedA : Demonic Nat from
  ⦃(⊤ : Prop)⦄ nested ⪯[Concretization.id] nestedA ⦃fun c a => c = a⦄
  using [nested] with finish

/--
info: def ContradictoryBranchTest.progA : Demonic Nat :=
do
  let x ←
    do
      Demonic.assert True
      pure (some 3)
  match x with
    | some v => do
      Demonic.assert True
      pure v
    | none => do
      Demonic.assert True
      pure 0
-/
#guard_msgs in
#print progA

/--
info: def ContradictoryBranchTest.nestedA : Demonic Nat :=
do
  let x ←
    do
      Demonic.assert True
      pure (some 3)
  let x_1 ←
    do
      Demonic.assert True
      pure (some 4)
  match x with
    | some v => do
      Demonic.assert True
      pure v
    | none =>
      match x_1 with
      | some v => do
        Demonic.assert True
        pure v
      | none => do
        Demonic.assert True
        pure 1
-/
#guard_msgs in
#print nestedA

end ContradictoryBranchTest
