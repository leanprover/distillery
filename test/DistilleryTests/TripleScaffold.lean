import Distillery.Refinement

/-!
# The bind rule at a functional return relation

`Refinement.bind_eq` is `Refinement.bind` at the return relation `fun cv av => ⌜f cv = av⌝` of the
first program. The continuations correspond at each concrete value `cv` and its image `f cv`.
-/

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels]
  {γ : Concretization CPred APred}
  [Heyting CPred] {CV AV CV₂ AV₂ : Type w} {P : CPred}
  {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
  {Q : CV₂ → AV₂ → CPred} {E : ERels}

theorem Refinement.bind_eq [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels]
    [EPostsConcretization.PostFree CPred APred AV AV₂ CEPosts AEPosts E] {f : CV → AV}
    (h₁ : ⦃P⦄ c₁ ⪯[γ] a₁ ⦃fun cv av => ⌜f cv = av⌝; E⦄)
    (h₂ : ∀ cv, ⦃(⊤ : CPred)⦄ (c₂ cv) ⪯[γ] (a₂ (f cv)) ⦃Q; E⦄) :
    ⦃P⦄ (c₁ >>= c₂) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ :=
  .bind h₁ fun cv av => .of_prop fun h => by rw [← h]; exact h₂ cv

end Distillery
