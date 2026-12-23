import Distillery.Demonic
import Distillery.Tactic.Distill.Command

/-!
# The equation of the fresh variable of `RefSpec.pure_Demonic`

`RefSpec.pure_Demonic` gives the continuation of `pure cv` a fresh variable `c` with the hypotheses
`c = cv` and `PureRefinement c x True R`. The abstract continuation is a hole applied to `x`, which
pattern unification assigns because `x` is a variable. The equation `c = cv` keeps the value of `c`.

In `prog`, the rule `abs_unit` abstracts every number to `()`, so the abstract value carries no
information. The verification condition `c = 7` of the post `fun c _ => c = 7` has the hypotheses
`c = 7` and `PureRefinement c x True fun _ _ => True`, and only the equation proves it.
-/

open Std.WP Lean.Order Distillery

namespace PureRelEqTest

@[distill_pure low] theorem abs_unit {c : Nat} : PureRefinement c () True fun _ _ => True :=
  PureRefinement.trivial

attribute [local distill] RefSpec.pure_Demonic

def prog : Demonic Nat := do let a ← pure 7; pure a

distill_def progA : Demonic Unit from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progA ⦃fun c _ => c = 7⦄
  using [prog] with finish

/--
info: def PureRelEqTest.progA : Demonic Unit :=
do
  Demonic.assert True
  pure PUnit.unit
-/
#guard_msgs in
#print progA

end PureRelEqTest
