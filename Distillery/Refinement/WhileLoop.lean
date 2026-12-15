import Distillery.FixLoop
import Distillery.Demonic.StateT
import Distillery.Refinement

/-!
# Refinement of `FixLoop` loops

`Refinement.forIn_fixLoop` is fixpoint induction over an abstract `FixLoop` loop. The concrete
program `c b` refines `FixLoop.mk.forIn b f` if, for every `g` with `c b` refining `g b` at each loop
value `b`, the program `c b` refines one iteration `FixLoop.step f g b` at each `b`. The abstract loop is the supremum of its finite unfoldings, so the induction
motive must be admissible. `Refinement.admissible` proves this for every concretization that
preserves suprema.

The loop `while' cond (← get) do body` of `StateT σ Demonic` tests `cond` on the state.
`wp_while_get_eq` unfolds one iteration of it. `Refinement.whileLoop_lockstep` refines one such
loop by another under `Concretization.ofStateRel J`: the conditions agree on `J`-related states,
and the bodies refine each other.
-/

open Std.WP Lean.Order

namespace Distillery

section
variable {CProg : Type _} {m : Type u → Type v} {CVal : Type _} {β : Type u}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type _}
  [Assertion CPred] [Assertion APred] [Assertion CEPosts] [Assertion AEPosts]
  [WP CProg CVal CPred CEPosts] [Monad m] [MonadTail m] [WPMonad m APred AEPosts] [Nonempty β] [WPCont (m β)]
  [Assertion ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem Refinement.forIn_fixLoop [Heyting CPred]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    {P : β → CPred} {c : β → CProg} {Q : CVal → β → CPred} {E : ERels}
    {f : Unit → β → m (ForInStep β)} (init : β)
    (h : ∀ g : β → m β, (∀ b, ⦃P b⦄ (c b) ⪯[γ] (g b) ⦃Q; E⦄) →
      ∀ b, ⦃P b⦄ (c b) ⪯[γ] (FixLoop.step f g b) ⦃Q; E⦄) :
    ⦃P init⦄ (c init) ⪯[γ] (FixLoop.mk.forIn init f) ⦃Q; E⦄ :=
  FixLoop.forIn_induct f (fun g => ∀ b, ⦃P b⦄ (c b) ⪯[γ] (g b) ⦃Q; E⦄)
    (admissible_pi_apply _ fun b => Refinement.admissible hγ (P b) (c b) Q E) h init

end

theorem wp_while_get_eq {σ : Type} (cond : σ → Bool) (body : StateT σ Demonic Unit)
    (Q : Unit → σ → Prop) (E : EStack⟨⟩) (s : σ) :
    wp (do while' cond (← get) do body : StateT σ Demonic Unit) Q E s =
      if cond s then
        wp body (fun _ s' => wp (do while' cond (← get) do body : StateT σ Demonic Unit) Q E s') E s
      else Q () s := by
  simp only [bind_pure_unit, FixLoop.forIn_eq_forIn]
  conv => lhs; rw [FixLoop.wp_forIn_eq]
  simp only [WPMonadExact.wp_bind_eq, WPMonad.wp_get_MonadState_apply_eq, StateT.wp_get_eq]
  cases cond s <;> simp only [Bool.false_eq_true, ↓reduceIte, WPMonadExact.wp_bind_eq,
    WPMonadExact.wp_pure_eq]

theorem Refinement.whileLoop_lockstep {Aσ Cσ : Type} (J : Cσ → Aσ → Prop)
    (ccond : Cσ → Bool) (cbody : StateT Cσ Demonic Unit)
    (acond : Aσ → Bool) (abody : StateT Aσ Demonic Unit)
    (hcond : ∀ cs as, J cs as → ccond cs = acond as)
    (hbody : ⦃(⊤ : Cσ → Prop)⦄ cbody ⪯[Concretization.ofStateRel J] abody ⦃fun _ _ => ⊤⦄) :
    ⦃(⊤ : Cσ → Prop)⦄ (do while' ccond (← get) do cbody : StateT Cσ Demonic Unit)
      ⪯[Concretization.ofStateRel J] (do while' acond (← get) do abody : StateT Aσ Demonic Unit)
      ⦃fun _ _ => ⊤⦄ := by
  simp only [bind_pure_unit]
  refine Refinement.forIn_fixLoop (c := fun _ => _) (P := fun _ => ⊤)
    (fun _ X => Concretization.ofStateRel_pred_iSup J X) _ fun g hg _ => ?_
  refine ⟨wrp_intro fun Qa E => ?_⟩
  intro cs hcs
  simp only [Lean.Order.top_meet, Concretization.ofStateRel_pred] at hcs
  obtain ⟨as, hJ, hwp⟩ := hcs
  rw [FixLoop.wp_step_eq] at hwp
  rw [FixLoop.forIn_eq_forIn, FixLoop.wp_forIn_eq]
  simp only [WPMonadExact.wp_bind_eq, WPMonad.wp_get_MonadState_apply_eq,
    StateT.wp_get_eq, hcond cs as hJ] at hwp ⊢
  cases hc : acond as
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, WPMonadExact.wp_pure_eq,
      Concretization.ofStateRel_post_top] at hwp ⊢
    exact ⟨(), as, hJ, hwp⟩
  · simp only [hc, ↓reduceIte, WPMonadExact.wp_bind_eq, WPMonadExact.wp_pure_eq] at hwp ⊢
    have hcb := (wrp_transport hbody.le_wrp (fun _ as' => wp (g ()) Qa E as') E) cs
      (by simp only [Lean.Order.top_meet, Concretization.ofStateRel_pred]; exact ⟨as, hJ, hwp⟩)
    simp only [Concretization.ofStateRel_post_top] at hcb
    refine WP.wp_monotone_post (x := cbody) ?_ cs hcb
    rintro _ cs' ⟨_, as', hJ', hwp'⟩
    exact (wrp_transport (hg ()).le_wrp Qa E) cs'
      (by simp only [Lean.Order.top_meet, Concretization.ofStateRel_pred]; exact ⟨as', hJ', hwp'⟩)

theorem refines_relEq_self {σ α} (P : σ → Prop) (a : StateT σ Demonic α) :
    ⦃P⦄ a ⪯[Concretization.ofStateRel (Eq : σ → σ → Prop)] a ⦃fun cv av => ⌜cv = av⌝⦄ := by
  refine ⟨wrp_intro fun Q E => ?_⟩
  intro cs hcs
  simp only [meet_apply, meet_prop_eq_and, Concretization.ofStateRel_pred] at hcs
  obtain ⟨-, as, rfl, hwp⟩ := hcs
  refine WP.wp_monotone_post (x := a) (post := Q) ?_ cs hwp
  intro cv cs' hq
  simp only [Concretization.post_eq, Concretization.ofStateRel_pred]
  exact ⟨cs', rfl, hq⟩

end Distillery
