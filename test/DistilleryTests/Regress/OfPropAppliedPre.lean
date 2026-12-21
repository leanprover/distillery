import DistilleryTests.TypeStrengthen

/-!
# A fixed postcondition `⌜cv = av⌝` substitutes its equation

The rule `refines_lift` of `DistilleryTests/TypeStrengthen.lean` has the fixed return relation
`fun cv av => ⌜cv = av⌝`. After the rule for `monadLift get` applies, the precondition of the
continuation is `⌜cv = av⌝ s`, the lifted proposition applied to the state argument `s`. The
deviation `D12` rewrites `⌜cv = av⌝ s` to the `Prop` element `⌜cv = av⌝`, which the engine lifts
into the local context and substitutes as `cv := av`. The rule for `monadLift (set (cv + 1))` then
matches the abstract program `set (av + 1)`. The bug: the engine kept `⌜cv = av⌝ s` as an opaque
hypothesis, and the rule for `monadLift (set (cv + 1))` failed with "No spec applicable". The
entry `abs_refl` abstracts the returned value `av`.
-/

open Std.WP Lean.Order Distillery

@[local distill_pure low] private theorem abs_refl {α : Type} {c : α} :
    PureRefinement c c True Eq :=
  fun _ => rfl

example : ⦃(⊤ : Nat → Prop)⦄ concInc ⪯[Concretization.id] absInc ⦃(⌜· = ·⌝)⦄ := by
  unfold absInc
  distill [concInc, refines_lift ⊤]
