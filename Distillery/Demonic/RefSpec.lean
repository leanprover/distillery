module

public import Distillery.Refinement.Basic
public import Distillery.Demonic.StateT

/-!
# The refinement specs of `Demonic`

`Refinement.pure_rel` lifts `PureRefinement` to programs: the abstract program of `pure cv` is
`do Demonic.assert P; pure av`, and the continuation receives `cv` as a variable `c` together with the
hypothesis `PureRefinement c x True Q`. `Refinement.fail` refines every concrete program by
`Demonic.fail`.

A concrete step with no abstract counterpart is a stutter step. Under `ofStateRepr f` it is sound
when it leaves `f` of the state unchanged (`wrp_stutter`). A concrete read in tail position
abstracts to `pure av` when the read leaves the abstract view unchanged (`wrp_read` under
`ofStateRepr f`). The specs of the `@[distill]` database are instances of these lemmas.
-/

public section

open Std.WP Lean.Order Distillery Distillery.Concretization

namespace Distillery

theorem Refinement.fail {CM : Type → Type} [Monad CM] [MonadicWP CM Prop EStack⟨⟩]
    [MonadicWP.IsLaxDistrib CM] {CV AV : Type}
    {P : Prop} {Q : CV → AV → Prop} {E : EStack⟨⟩} (c : CM CV) :
    ⦃P⦄ c ⪯[Concretization.id] (Demonic.fail : Demonic AV) ⦃Q; E⦄ :=
  ⟨wrp_intro fun _ _ => PartialOrder.rel_trans (meet_le_right _ _) fun h => by
    simp only [Concretization.id_pred, Demonic.wp_fail_eq, bot_prop_eq] at h⟩

theorem Refinement.pure_rel {CM : Type → Type} [Monad CM] [MonadicWP CM Prop EStack⟨⟩]
    [MonadicWP.IsLaxDistrib CM]
    {CV AV : Type} {cv : CV} {av : AV} {P : Prop} {R : CV → AV → Prop}
    (h : PureRefinement cv av P R) {Q : CV → AV → Prop} {E : EStack⟨⟩} :
    ⦃(∀ c x, c = cv → PureRefinement c x True R → Q c x)⦄ (Pure.pure cv : CM CV)
      ⪯[Concretization.id] (Demonic.assert P >>= fun _ => Pure.pure av) ⦃Q; E⦄ := by
  by_cases hP : P
  · rw [Demonic.assert_bind_of_pos hP]
    exact ⟨PartialOrder.rel_trans (fun hpre => hpre cv av rfl (PureRefinement.of_rel (h hP)))
      (wrp_pure cv av)⟩
  · rw [Demonic.assert_bind_of_neg hP]
    exact Refinement.fail _

section
variable {Cσ Aσ CV CV₂ AV : Type}

theorem wrp_stutter (f : Cσ → Aσ) (c₁ : StateT Cσ Demonic CV) (c₂ : CV → StateT Cσ Demonic CV₂)
    (a : StateT Aσ Demonic AV) (Q : CV₂ → AV → Cσ → Prop) (E : EStack⟨⟩) :
    (fun s => wp c₁ (fun v s' => f s' = f s ∧ wrp (ofStateRepr f) (c₂ v) a Q E s') E s)
      ⊑ wrp (ofStateRepr f) (c₁ >>= c₂) a Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and] at hs
  obtain ⟨h, ha⟩ := hs
  rw [wp_bind_StateT]
  refine WP.wp_mono_post (x := c₁) ?_ s h
  rintro v s' ⟨hf, hw⟩
  refine wrp_transport (P := wrp (ofStateRepr f) (c₂ v) a Q E) PartialOrder.rel_refl Qa Ea s' ?_
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at ha ⊢
  rw [hf]
  exact ⟨hw, ha⟩

theorem wrp_read (f : Cσ → Aσ) (c : StateT Cσ Demonic CV) (av : AV) (Q : CV → AV → Cσ → Prop)
    (E : EStack⟨⟩) :
    (fun s => wp c (fun v s' => f s' = f s ∧ Q v av s') E s)
      ⊑ wrp (ofStateRepr f) c (pure av : StateT Aσ Demonic AV) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and] at hs
  obtain ⟨h, ha⟩ := hs
  simp only [ofStateRepr_pred, StateT.wp_apply_eq, StateT.run_pure, Demonic.wp_pure_eq] at ha
  refine WP.wp_mono_post (x := c) ?_ s h
  rintro v s' ⟨hf, hq⟩
  simp only [post_pi, ofStateRepr_pred]
  exact ⟨av, hq, by rw [hf]; exact ha⟩

end

end Distillery
