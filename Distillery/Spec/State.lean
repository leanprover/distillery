import Distillery.Refinement

/-!
# Specs of `get` under the state relations

`RelSpec.ofStateRel.get_StateT` relates the concrete `get` of `StateT Cσ m` to the abstract `get` of
`StateT Aσ n` under `ofStateRel J`, for every pair of base monads whose assertions are `Prop`. The
two results are the two states, and `J` relates them.
-/

open Std.WP Lean.Order
open Distillery.Concretization (ofStateRel ofStateRel_pred)

namespace Distillery

universe v w'

variable {m : Type → Type v} [Monad m] {CEPosts AEPosts : Type w'} {ERels : Type _}
  [CompleteLattice CEPosts] [CompleteLattice AEPosts] [MonadicWP m Prop CEPosts]
  [MonadicWP.IsLaxDistrib m] [CompleteLattice ERels]
  {Cσ Aσ : Type} [EPostsConcretization (Cσ → Prop) (Aσ → Prop) CEPosts AEPosts ERels] {E : ERels}
  {n : Type → Type v} [Monad n] [MonadicWP n Prop AEPosts] [MonadicWP.IsDistrib n]

theorem RelSpec.ofStateRel.get_StateT (J : Cσ → Aσ → Prop) :
    (⊤ : Cσ → Prop) ⊑ wrp (ofStateRel J) (get : StateT Cσ m Cσ) (get : StateT Aσ n Aσ)
      (fun cs as s => s = cs ∧ J cs as) E := by
  refine wrp_intro fun Qa Ea s hs => ?_
  simp only [top_meet, ofStateRel_pred, MonadicWP.wp_get_MonadState_apply_eq,
    StateT.wp_apply_eq, MonadStateOf.get] at hs
  obtain ⟨as, hJ, h⟩ := hs
  rw [show StateT.get.run as = (Pure.pure (as, as) : n _) from rfl, MonadicWP.wp_pure_eq] at h
  refine MonadicWP.le_wp_get_StateT_apply (m := m) _ _ s ?_
  simp only [Concretization.post_pi, ofStateRel_pred, true_and]
  exact ⟨as, hJ, as, hJ, h⟩

end Distillery
