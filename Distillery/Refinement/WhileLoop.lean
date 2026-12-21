import Distillery.FixLoop
import Distillery.Demonic.StateT
import Distillery.Refinement
import Distillery.Spec.Loop
import Distillery.Spec.State

/-!
# Refinement of `FixLoop` loops

`Refinement.forIn_fixLoop` is fixpoint induction over an abstract `FixLoop` loop. The concrete
program `c b` refines `FixLoop.mk.forIn b f` if, for every `g` with `c b` refining `g b` at each loop
value `b`, the program `c b` refines one iteration `FixLoop.step f g b` at each `b`. The abstract loop is the supremum of its finite unfoldings, so the induction
motive must be admissible. `Refinement.admissible` proves this for every concretization that
preserves suprema.

`Refinement.whileLoop_lockstep` refines `while' cond (← get) do body` in `StateT σ Demonic` by
another such loop under `Concretization.ofStateRel J`: the conditions agree on `J`-related states,
and the bodies refine each other. Its proof is `RefSpec.forIn_fixLoop_lockstep` with
`RefSpec.ofStateRel.get_StateT` for the two reads of the state.
-/

open Std.WP Lean.Order

namespace Distillery

section
variable {CProg : Type _} {m : Type u → Type v} {CVal : Type _} {β : Type u}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type _}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [Monad m] [MonadTail m] [MonadicWP m APred AEPosts]
  [MonadicWP.IsLaxDistrib m] [Nonempty β] [WPCont (m β)]
  [CompleteLattice ERels] [EPostsConcretization CPred APred β CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

omit [MonadicWP.IsLaxDistrib m] in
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

theorem Refinement.whileLoop_lockstep {Aσ Cσ : Type} (J : Cσ → Aσ → Prop)
    (ccond : Cσ → Prop) [DecidablePred ccond] (cbody : StateT Cσ Demonic Unit)
    (acond : Aσ → Prop) [DecidablePred acond] (abody : StateT Aσ Demonic Unit)
    (hcond : ∀ cs as, J cs as → (ccond cs ↔ acond as))
    (hbody : ⦃(⊤ : Cσ → Prop)⦄ cbody ⪯[Concretization.ofStateRel J] abody ⦃fun _ _ => ⊤⦄) :
    ⦃(⊤ : Cσ → Prop)⦄ (do while' ccond (← get) do cbody : StateT Cσ Demonic Unit)
      ⪯[Concretization.ofStateRel J] (do while' acond (← get) do abody : StateT Aσ Demonic Unit)
      ⦃fun _ _ => ⊤⦄ := by
  refine Refinement.bind ⟨?_⟩ fun _ _ => Refinement.pure_pure PartialOrder.rel_refl
  refine RefSpec.forIn_fixLoop_lockstep (fun _ X => Concretization.ofStateRel_pred_iSup J X)
    (fun _ _ => ⊤) fun _ _ => ?_
  refine (Refinement.bind ⟨RefSpec.ofStateRel.get_StateT (m := Demonic) (n := Demonic) J⟩
    fun cs as => ?_).le_wrp
  refine ⟨Refinement.le_wrp_of_pre (Refinement.of_prop (p := J cs as) fun hJ => ?_) fun _ h => by
    simpa only [CompleteLattice.ofProp_apply, CompleteLattice.ofProp_prop_eq] using h.2⟩
  by_cases hc : ccond cs
  · rw [ite_eq_left hc, ite_eq_left ((hcond cs as hJ).1 hc)]
    exact Refinement.bind hbody fun _ _ => Refinement.pure_pure PartialOrder.rel_refl
  · rw [ite_eq_right hc, ite_eq_right (mt (hcond cs as hJ).2 hc)]
    exact Refinement.pure_pure PartialOrder.rel_refl

theorem refines_relEq_self {σ α} (P : σ → Prop) (a : StateT σ Demonic α) :
    ⦃P⦄ a ⪯[Concretization.ofStateRel (Eq : σ → σ → Prop)] a ⦃fun cv av => ⌜cv = av⌝⦄ := by
  refine ⟨wrp_intro fun Q E => ?_⟩
  intro cs hcs
  simp only [meet_apply, meet_prop_eq_and, Concretization.ofStateRel_pred] at hcs
  obtain ⟨-, as, rfl, hwp⟩ := hcs
  refine WP.wp_mono_post (x := a) (post := Q) ?_ cs hwp
  intro cv cs' hq
  simp only [Concretization.post_eq, Concretization.ofStateRel_pred]
  exact ⟨cs', rfl, hq⟩

end Distillery
