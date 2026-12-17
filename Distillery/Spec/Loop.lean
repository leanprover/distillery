import Distillery.FixLoop
import Distillery.Refinement

/-!
# Lockstep spec of `FixLoop` loops

`RelSpec.forIn_fixLoop_lockstep` relates a concrete `FixLoop` loop to an abstract `FixLoop` loop
under every concretization `γ` that preserves suprema. The relation `R bc ba` between the concrete
loop value `bc` and the abstract loop value `ba` holds at the start. One iteration of the two
bodies keeps `R`, and both bodies continue or both stop. At the stop, the bodies establish the
return relation `Q`.

Example. `ofStateRepr f` and `ofStateRel J` preserve suprema (`ofStateRepr_pred_iSup`,
`Concretization.ofStateRel_pred_iSup`), so the spec holds for both over every pair of monads with a
`FixLoop` loop.
-/

open Std.WP Lean.Order

namespace Distillery

theorem Concretization.ofStateRepr_pred_iSup {Cσ Aσ : Type} (f : Cσ → Aσ) {ι : Type _}
    (X : ι → Aσ → Prop) :
    (ofStateRepr f).pred (iSup X) ⊑ iSup fun i => (ofStateRepr f).pred (X i) := by
  intro cs h
  simp only [ofStateRepr_pred, iSup_apply, iSup_prop_eq_exists] at h ⊢
  exact h

namespace RelSpec

universe u v w w'

variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem forIn_fixLoop_lockstep [Heyting CPred] {βc βa : Type w} [Nonempty βa] [WPCont (AM βa)]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (R : βc → βa → CPred) {Q : βc → βa → CPred} {E : ERels} {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hbody : ∀ bc ba, R bc ba ⊑ wrp γ (fc () bc) (fa () ba) (fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥) E) :
    R cinit ainit ⊑ wrp γ (forIn FixLoop.mk cinit fc) (forIn FixLoop.mk ainit fa) Q E := by
  refine (FixLoop.forIn_induct fa
    (fun g => ∀ bc ba, ⦃R bc ba⦄ (forIn FixLoop.mk bc fc) ⪯[γ] (g ba) ⦃Q; E⦄)
    (admissible_pi _ fun bc => admissible_pi_apply _ fun ba =>
      Refinement.admissible hγ _ _ _ _)
    (fun g ih bc ba => ?_) cinit ainit).le_wrp
  rw [FixLoop.forIn_eq_forIn, FixLoop.forIn_eq, FixLoop.step]
  refine Refinement.bind ⟨hbody bc ba⟩ fun rc ra => ?_
  cases rc <;> cases ra
  · exact Refinement.pure_pure PartialOrder.rel_refl
  · exact ⟨bot_le _⟩
  · exact ⟨bot_le _⟩
  · exact ih _ _

end RelSpec

end Distillery
