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

`Refinement.forIn_lockstep` refines a `FixLoop` loop by another under `Concretization.ofStateRel J`.
The relation `R bc ba` between the concrete loop value `bc` and the abstract loop value `ba` holds at
the start. One iteration of the two bodies keeps `R`, and both bodies continue or both stop. At the
stop, the bodies establish the return relation `Q`.

`Refinement.whileLoop_lockstep` instantiates it for `while' cond (← get) do body` in
`StateT σ Demonic`: the conditions agree on `J`-related states, and the bodies refine each other.
`Refinement.get_ofStateRel` relates the two reads of the state.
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
  [CompleteLattice ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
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

theorem Refinement.get_ofStateRel {Cσ Aσ : Type} (J : Cσ → Aσ → Prop) :
    ⦃(⊤ : Cσ → Prop)⦄ (get : StateT Cσ Demonic Cσ) ⪯[Concretization.ofStateRel J]
      (get : StateT Aσ Demonic Aσ) ⦃fun cs as s => s = cs ∧ J cs as⦄ := by
  refine ⟨wrp_intro fun Qa E => ?_⟩
  intro cs hcs
  simp only [Lean.Order.top_meet, Concretization.ofStateRel_pred] at hcs
  obtain ⟨as, hJ, hwp⟩ := hcs
  simp only [MonadicWP.wp_get_MonadState_apply_eq, StateT.wp_get_eq] at hwp ⊢
  simp only [Concretization.post_pi, Concretization.ofStateRel_pred, true_and]
  exact ⟨as, hJ, as, hJ, hwp⟩

theorem Refinement.forIn_lockstep {Cσ Aσ βc βa : Type} {J : Cσ → Aσ → Prop}
    (R : βc → βa → Cσ → Prop) {Q : βc → βa → Cσ → Prop} {cinit : βc} {ainit : βa}
    {fc : Unit → βc → StateT Cσ Demonic (ForInStep βc)}
    {fa : Unit → βa → StateT Aσ Demonic (ForInStep βa)}
    (hbody : ∀ bc ba, ⦃R bc ba⦄ (fc () bc) ⪯[Concretization.ofStateRel J] (fa () ba)
      ⦃fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[Concretization.ofStateRel J]
      (forIn FixLoop.mk ainit fa) ⦃Q⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  refine FixLoop.forIn_induct fa
    (fun g => ∀ bc ba, ⦃R bc ba⦄ (forIn FixLoop.mk bc fc) ⪯[Concretization.ofStateRel J] (g ba) ⦃Q⦄)
    (admissible_pi _ fun bc => admissible_pi_apply _ fun ba =>
      Refinement.admissible (fun _ X => Concretization.ofStateRel_pred_iSup J X) _ _ _ _)
    (fun g ih bc ba => ?_) cinit ainit
  rw [FixLoop.forIn_eq_forIn, FixLoop.forIn_eq, FixLoop.step]
  refine Refinement.bind (hbody bc ba) fun rc ra => ?_
  cases rc <;> cases ra
  · exact Refinement.pure_pure PartialOrder.rel_refl
  · exact ⟨bot_le _⟩
  · exact ⟨bot_le _⟩
  · exact ih _ _

theorem Refinement.whileLoop_lockstep {Aσ Cσ : Type} (J : Cσ → Aσ → Prop)
    (ccond : Cσ → Prop) [DecidablePred ccond] (cbody : StateT Cσ Demonic Unit)
    (acond : Aσ → Prop) [DecidablePred acond] (abody : StateT Aσ Demonic Unit)
    (hcond : ∀ cs as, J cs as → (ccond cs ↔ acond as))
    (hbody : ⦃(⊤ : Cσ → Prop)⦄ cbody ⪯[Concretization.ofStateRel J] abody ⦃fun _ _ => ⊤⦄) :
    ⦃(⊤ : Cσ → Prop)⦄ (do while' ccond (← get) do cbody : StateT Cσ Demonic Unit)
      ⪯[Concretization.ofStateRel J] (do while' acond (← get) do abody : StateT Aσ Demonic Unit)
      ⦃fun _ _ => ⊤⦄ := by
  refine Refinement.bind (Refinement.forIn_lockstep (Q := fun _ _ => ⊤) (fun _ _ => ⊤)
    fun _ _ => ?_) fun _ _ => Refinement.pure_pure PartialOrder.rel_refl
  refine Refinement.bind (Refinement.get_ofStateRel J) fun cs as => ?_
  refine Refinement.weaken (Refinement.of_prop (p := J cs as) fun hJ => ?_) fun _ h => by
    simpa only [CompleteLattice.ofProp_apply, CompleteLattice.ofProp_prop_eq] using h.2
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
