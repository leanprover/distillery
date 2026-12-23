import Distillery

/-!
# A spec with a fixed exception relation of a concrete-only layer

The concrete program `throwC` throws in `Except Nat`, and the abstract program runs in `Id`, which
has no exception layer. The exception relation of the layer is then `Nat → Int → Prop`: it relates
the concrete exception to an abstract return value. The spec `RefSpec.throwC` fixes that relation to
`fun ec av => ec = 3 ∧ av = 0`, and the goal has the relation `fun ec av => ec < 5 ∧ av = 0`. The
rule built from `RefSpec.throwC` weakens the relation of the spec to the relation of the goal with
the VC `∀ ec av, ec = 3 ∧ av = 0 → ec < 5 ∧ av = 0`.

The test pins the deviation "rule construction for `wrp` specs" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.ConcreteOnlyExceptionRelation

def throwC : Except Nat Int := MonadExceptOf.throw 3

@[local distill] theorem RefSpec.throwC {Q : Int → Int → Prop} :
    ⦃(⊤ : Prop)⦄ ConcreteOnlyExceptionRelation.throwC ⪯[Concretization.id] (pure 0 : Id Int) ⦃Q;
      fun ec av => ec = 3 ∧ av = 0⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  simp only [ConcreteOnlyExceptionRelation.throwC, MonadicWP.wp_throw_Except_apply_eq, EPostsConcretization.ePosts_exit,
    Concretization.post_prop, Concretization.id_pred, MonadicWP.wp_pure_eq, Lean.Order.top_meet]
  exact fun h => ⟨0, by simp, h⟩

noncomputable def prog : Except Nat Int := throwC

distill_def progA : Id Int from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progA ⦃fun _ _ => True; fun ec av => ec < 5 ∧ av = 0⦄
  using [prog]

/--
info: def Distillery.ConcreteOnlyExceptionRelation.progA : Id Int :=
pure 0
-/
#guard_msgs in
#print progA

end Distillery.ConcreteOnlyExceptionRelation
