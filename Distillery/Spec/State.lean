import Distillery.Refinement
import Distillery.Tactic.Distill.Command

/-!
# Specs of `get` and `modify` under the state relations

`RefSpec.ofStateRel.get_StateT` relates the concrete `get` of `StateT Cσ m` to the abstract `get` of
`StateT Aσ n` under `ofStateRel J`, for every pair of base monads whose assertions are `Prop`. The
two results are the two states, and `J` relates them.

`RefSpec.ofStateRepr.modify_exit` relates `modify f` of `ExceptT εc (StateT σ CM)` to `modify f` of
`StateT σ AM` under `ofStateRepr id`, for every pair of base monads `CM` and `AM` with the same
assertions `L`. The layer `εc` is an exit layer that only the concrete program has.
-/

open Std.WP Lean.Order
open Distillery.Concretization (ofStateRel ofStateRel_pred ofStateRepr ofStateRepr_pred)

namespace Distillery

universe v w'

section
variable {m : Type → Type v} [Monad m] {CEPosts AEPosts : Type w'} {ERels : Type _}
  [CompleteLattice CEPosts] [CompleteLattice AEPosts] [MonadicWP m Prop CEPosts]
  [MonadicWP.IsLaxDistrib m] [CompleteLattice ERels]
  {Cσ Aσ : Type} [EPostsConcretization (Cσ → Prop) (Aσ → Prop) Aσ CEPosts AEPosts ERels] {E : ERels}
  {n : Type → Type v} [Monad n] [MonadicWP n Prop AEPosts] [MonadicWP.IsDistrib n]

theorem RefSpec.ofStateRel.get_StateT (J : Cσ → Aσ → Prop) :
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

end

section
variable {CM AM : Type → Type} {L CEPosts AEPosts ERels : Type} {εc σ : Type}
  [Monad CM] [LawfulMonad CM] [Monad AM]
  [CompleteLattice L] [CompleteLattice CEPosts] [CompleteLattice AEPosts]
  [MonadicWP CM L CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM L AEPosts] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization (σ → L) (σ → L) PUnit CEPosts AEPosts ERels]

@[distill] theorem RefSpec.ofStateRepr.modify_exit {f : σ → σ} {Q : PUnit → PUnit → σ → L}
    {E : (εc → PUnit → σ → L) × ERels} :
    (fun t => Q () () (f t)) ⊑ wrp (ofStateRepr id)
      (modify f : ExceptT εc (StateT σ CM) PUnit) (modify f : StateT σ AM PUnit) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro t
  have ha : wp (modify f : StateT σ AM PUnit) Qa Ea t = Qa () (f t) := by
    show wp (Pure.pure ((), f t) : AM (PUnit × σ)) (fun x => Qa x.1 x.2) Ea = _
    rw [MonadicWP.wp_pure_eq]
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_monadLift_ExceptT_apply
    (m := StateT σ CM) (modify f) _ _ t)
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_modifyGet_StateT_apply (m := CM) _ _ _ t)
  simp only [meet_apply, ofStateRepr_pred, id, ha, Concretization.post, iSup_apply]
  exact le_iSup (fun av => Q () av (f t) ⊓ Qa av (f t)) ()

end

end Distillery
