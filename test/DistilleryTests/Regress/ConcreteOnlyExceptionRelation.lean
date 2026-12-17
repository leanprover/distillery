import Distillery

/-!
# A spec with a fixed exception relation of a concrete-only layer

The concrete program `throwC` throws in `Except Nat`, and the abstract program runs in `Id`, which
has no exception layer. The exception relation of the layer is then `Nat → Prop`: it binds the
concrete exception only. The spec `wrp_throwC` fixes that relation to `fun ec => ec = 3`, and the
goal has the relation `fun ec => ec < 5`. The rule built from `wrp_throwC` weakens the relation of
the spec to the relation of the goal with the VC `∀ ec, ec = 3 → ec < 5`, which binds one exception.

The test pins the deviation "rule construction for `wrp` specs" of `docs/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.ConcreteOnlyExceptionRelation

def throwC : Except Nat Int := MonadExceptOf.throw 3

@[local distill] theorem wrp_throwC {Q : Int → Int → Prop} :
    (⊤ : Prop) ⊑ wrp (Concretization.id Prop) throwC (pure 0 : Id Int) Q (fun ec => ec = 3) := by
  refine wrp_intro fun Qa Ea => ?_
  simp only [throwC, MonadicWP.wp_throw_Except_apply_eq, EPostsConcretization.ePosts_fill]
  exact fun _ => trivial

noncomputable def prog : Except Nat Int := throwC

distill_def progA : Id Int from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id Prop] progA ⦃fun _ _ => True; fun ec => ec < 5⦄
  using [prog]

/--
info: def Distillery.ConcreteOnlyExceptionRelation.progA : Id Int :=
pure 0
-/
#guard_msgs in
#print progA

end Distillery.ConcreteOnlyExceptionRelation
