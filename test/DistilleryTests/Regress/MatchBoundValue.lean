import Distillery.Demonic
import Distillery.Tactic.Distill.Command

/-!
# A match on a variable with a known value

`RefSpec.pure_Demonic` gives the continuation of `pure (some 3)` a fresh variable `c` with the
hypothesis `some 3 = c`. The postcondition `match c with | some v => v = 3 | none => False` reduces
to `3 = 3` by this hypothesis, so `distill` closes the goal and creates no goal for the `none` arm.

In the second example, the hypothesis `y = c` between two variables follows `y = some 3`. The match
on `y` still reduces by `y = some 3`.
-/

open Std.WP Lean.Order Distillery

namespace MatchBoundValueTest

@[distill_pure low] theorem abs_eq {α : Type} {c : α} : PureRefinement c c True Eq :=
  fun _ => rfl

example : ⦃(⊤ : Prop)⦄ (pure (some 3) : Demonic (Option Nat)) ⪯[Concretization.id]
    (Demonic.assert True >>= fun _ => pure (some 3))
    ⦃fun c _ => match c with | some v => v = 3 | none => False⦄ := by
  distill

example : ⦃(⊤ : Prop)⦄ (pure (some 3) : Demonic (Option Nat)) ⪯[Concretization.id]
    (Demonic.assert True >>= fun _ => pure (some 3))
    ⦃fun c _ => ∀ y, y = some 3 → y = c → match y with | some v => v = 3 | none => False⦄ := by
  distill

end MatchBoundValueTest
