module

public import Distillery.Refinement
public import Distillery.RefSpec.Basic
public import Distillery.Tactic.Distill.Command

/-!
# Spec of `modify` under a state abstraction

`RefSpec.ofStateRepr.modify_exit` relates `modify f` of `ExceptT εc (StateT σ CM)` to `modify f` of
`StateT σ AM` under `ofStateRepr id`, for every pair of base monads `CM` and `AM` with the same
assertions `L`. The layer `εc` is an exit layer that only the concrete program has.
-/

public section

open Std.WP Lean.Order
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery

section
variable {CM AM : Type → Type} {L CEPosts AEPosts ERels : Type} {εc σ : Type}
  [Monad CM] [LawfulMonad CM] [Monad AM]
  [CompleteLattice L] [CompleteLattice CEPosts] [CompleteLattice AEPosts]
  [MonadicWP CM L CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM L AEPosts] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization (σ → L) (σ → L) PUnit CEPosts AEPosts ERels]

@[distill] theorem RefSpec.ofStateRepr.modify_exit {f : σ → σ} {Q : PUnit → PUnit → σ → L}
    {E : (εc → PUnit → σ → L) × ERels} :
    ⦃fun t => Q () () (f t)⦄ (modify f : ExceptT εc (StateT σ CM) PUnit) ⪯[ofStateRepr id]
      (modify f : StateT σ AM PUnit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t
  have ha : wp (modify f : StateT σ AM PUnit) Qa Ea t = Qa () (f t) := by
    rw [StateT.wp_apply_eq, StateT.run_modify, MonadicWP.wp_pure_eq]
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_monadLift_ExceptT_apply
    (m := StateT σ CM) (modify f) _ _ t)
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_modifyGet_StateT_apply (m := CM) _ _ _ t)
  simp only [meet_apply, ofStateRepr_pred, id, ha, Concretization.post, iSup_apply]
  exact le_iSup (fun av => Q () av (f t) ⊓ Qa av (f t)) ()

end

end Distillery
