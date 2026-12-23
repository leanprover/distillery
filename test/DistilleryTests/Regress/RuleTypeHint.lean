import Distillery

/-!
# The type hint of a spec rule

The rule built from a spec has the pattern `Sym.preprocessType T`, where `T` is the type of the
proof of the rule. If the two types differ, the proof of the rule carries the type hint
`Sym.preprocessType T`. The specs of the test relate `throwC` of `Except Nat Int` to itself with a
fixed exception relation:

* `RefSpec.throwC_abbrev` states the relation with the reducible abbreviation `IsThree`, and
  `Sym.preprocessType` unfolds `IsThree ec` to `ec = 3`. Its rule has a type hint.
* `RefSpec.throwC` states the relation with `ec = 3`. The type of its rule has no reducible
  constant, and the rule has no type hint.

Each `distill_def` applies one of the rules, and the kernel checks its proof.

The test pins the deviation "rule construction for `wrp` specs" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.RuleTypeHint

def throwC : Except Nat Int := MonadExceptOf.throw 3

abbrev IsThree (n : Nat) : Prop := n = 3

theorem RefSpec.throwC {Q : Int → Int → Prop} :
    ⦃(⊤ : Prop)⦄ RuleTypeHint.throwC ⪯[Concretization.id] RuleTypeHint.throwC ⦃Q; fun ec ea => ec = 3 ∧ ea = 3⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  simp only [RuleTypeHint.throwC, MonadicWP.wp_throw_Except_apply_eq, EPostsConcretization.ePosts_fun,
    Concretization.post_prop, Concretization.id_pred, Lean.Order.top_meet]
  exact fun h => ⟨3, by simp, h⟩

theorem RefSpec.throwC_abbrev {Q : Int → Int → Prop} :
    ⦃(⊤ : Prop)⦄ RuleTypeHint.throwC ⪯[Concretization.id] RuleTypeHint.throwC ⦃Q; fun ec ea => IsThree ec ∧ ea = 3⦄ :=
  RefSpec.throwC

distill_def progA : Except Nat Int from
  ⦃(⊤ : Prop)⦄ throwC ⪯[Concretization.id] progA ⦃fun _ _ => True; fun ec ea => ec < 5 ∧ ea = 3⦄
  using [throwC, RefSpec.throwC_abbrev]

example : progA = throwC := rfl

distill_def progB : Except Nat Int from
  ⦃(⊤ : Prop)⦄ throwC ⪯[Concretization.id] progB ⦃fun _ _ => True; fun ec ea => ec < 5 ∧ ea = 3⦄
  using [throwC, RefSpec.throwC]

example : progB = throwC := rfl

end Distillery.RuleTypeHint
