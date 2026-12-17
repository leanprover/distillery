import Distillery.Spec.Basic

/-!
# Specs for the state concretizations

The specs of this file hold for `StateT Cσ m` over every base monad `m` whose assertions are `Prop`,
against every abstract program whose assertions are `Aσ → Prop`.

`Spec.ofStateRepr.bind_stutter_StateT` is `Spec.bind_stutter` under `ofStateRepr f`: the stutter
step `c₁` keeps `f` of the state. `Spec.ofStateRepr.pure_StateT` is its instance with `c₂ := pure`
against the abstract `pure av`. `Spec.ofStateRel.bind_stutter_StateT` and
`Spec.ofStateRel.pure_StateT` are the same specs under `ofStateRel J`: the stutter step keeps `J`
with a fixed abstract state `as`.
-/

open Std.WP Lean.Order
open Distillery.Concretization (ofStateRepr ofStateRepr_pred ofStateRel ofStateRel_pred)

namespace Distillery.Spec

universe v w'

variable {m : Type → Type v} [Monad m] {CEPosts AEPosts : Type w'} {ERels : Type _}
  [CompleteLattice CEPosts] [CompleteLattice AEPosts] [MonadicWP m Prop CEPosts]
  [MonadicWP.IsLaxDistrib m] [CompleteLattice ERels]
  {Cσ Aσ CV CV₂ : Type} {AProg : Type _} {AVal : Type}
  [EPostsConcretization (Cσ → Prop) (Aσ → Prop) CEPosts AEPosts ERels]
  {c₁ : StateT Cσ m CV} {c₂ : CV → StateT Cσ m CV₂} {E : ERels} {E' : CEPosts}

section
variable [WP AProg AVal (Aσ → Prop) AEPosts] {a : AProg} {Q : CV₂ → AVal → Cσ → Prop}

theorem ofStateRepr.bind_stutter_StateT (f : Cσ → Aσ)
    (hE : ∀ Ea : AEPosts, E' ⊑ EPostsConcretization.ePosts (ofStateRepr (L := Prop) f) E Ea) :
    (fun s => wp c₁ (fun v s' => f s' = f s ∧ wrp (ofStateRepr f) (c₂ v) a Q E s') E' s) ⊑
      wrp (ofStateRepr f) (c₁ >>= c₂) a Q E := by
  refine PartialOrder.rel_trans (le_iInf _ _ fun Pa => le_himp fun s hs => ?_) (bind_stutter hE)
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
  refine WP.wp_mono_post (x := c₁) ?_ s hs.1
  rintro v s' ⟨hf, hw⟩
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
  exact ⟨hw, hf ▸ hs.2⟩

theorem ofStateRel.bind_stutter_StateT (J : Cσ → Aσ → Prop)
    (hE : ∀ Ea : AEPosts, E' ⊑ EPostsConcretization.ePosts (ofStateRel J) E Ea) :
    (⨅ as, (J · as) ⇨ wp c₁ (fun v s' => J s' as ∧ wrp (ofStateRel J) (c₂ v) a Q E s') E') ⊑
      wrp (ofStateRel J) (c₁ >>= c₂) a Q E := by
  refine PartialOrder.rel_trans (le_iInf _ _ fun Pa => le_himp fun s hs => ?_) (bind_stutter hE)
  simp only [meet_apply, meet_prop_eq_and, ofStateRel_pred, iInf_apply, himp_apply,
    iInf_prop_eq_forall, himp_prop_eq_imp] at hs
  obtain ⟨h, as, hJ, hPa⟩ := hs
  refine WP.wp_mono_post (x := c₁) ?_ s (h as hJ)
  rintro v s' ⟨hJ', hw⟩
  simp only [meet_apply, meet_prop_eq_and, ofStateRel_pred]
  exact ⟨hw, as, hJ', hPa⟩

end

section
variable [LawfulMonad m] {AM : Type → Type v} [Monad AM] [MonadicWP AM (Aσ → Prop) AEPosts]
  [MonadicWP.IsDistrib AM] {c : StateT Cσ m CV} {AV : Type} {Q : CV → AV → Cσ → Prop}

theorem ofStateRepr.pure_StateT (f : Cσ → Aσ) (av : AV)
    (hE : ∀ Ea : AEPosts, E' ⊑ EPostsConcretization.ePosts (ofStateRepr (L := Prop) f) E Ea) :
    (fun s => wp c (fun v s' => f s' = f s ∧ Q v av s') E' s) ⊑
      wrp (ofStateRepr f) c (Pure.pure av : AM AV) Q E := by
  have h := ofStateRepr.bind_stutter_StateT (c₁ := c) (c₂ := Pure.pure) (a := (Pure.pure av : AM AV))
    (Q := Q) f hE
  rw [bind_pure] at h
  refine PartialOrder.rel_trans (fun s hs => WP.wp_mono_post (x := c) ?_ s hs) h
  exact fun v s' ⟨hf, hq⟩ => ⟨hf, Spec.pure_plain (CM := StateT Cσ m) (AM := AM) v av s' hq⟩

theorem ofStateRel.pure_StateT (J : Cσ → Aσ → Prop) (av : AV)
    (hE : ∀ Ea : AEPosts, E' ⊑ EPostsConcretization.ePosts (ofStateRel J) E Ea) :
    (⨅ as, (J · as) ⇨ wp c (fun v s' => J s' as ∧ Q v av s') E') ⊑
      wrp (ofStateRel J) c (Pure.pure av : AM AV) Q E := by
  have h := ofStateRel.bind_stutter_StateT (c₁ := c) (c₂ := Pure.pure) (a := (Pure.pure av : AM AV))
    (Q := Q) J hE
  rw [bind_pure] at h
  refine PartialOrder.rel_trans (iInf_mono fun as => himp_mono_right_of_le fun s hs =>
    WP.wp_mono_post (x := c) ?_ s hs) h
  exact fun v s' ⟨hJ, hq⟩ => ⟨hJ, Spec.pure_plain (CM := StateT Cσ m) (AM := AM) v av s' hq⟩

end

section
variable {n : Type → Type v} [Monad n] [MonadicWP n Prop AEPosts] [MonadicWP.IsDistrib n]

theorem ofStateRepr.get_StateT (f : Cσ → Aσ) :
    (⊤ : Cσ → Prop) ⊑ wrp (ofStateRepr f) (get : StateT Cσ m Cσ) (get : StateT Aσ n Aσ)
      (fun cs as s => s = cs ∧ f cs = as) E := by
  refine wrp_intro fun Qa Ea s hs => ?_
  simp only [top_meet, ofStateRepr_pred, MonadicWP.wp_get_MonadState_apply_eq,
    StateT.wp_apply_eq, MonadStateOf.get] at hs
  rw [show StateT.get.run (f s) = (Pure.pure (f s, f s) : n _) from rfl, MonadicWP.wp_pure_eq] at hs
  refine MonadicWP.le_wp_get_StateT_apply (m := m) _ _ s ?_
  simp only [Concretization.post_pi, ofStateRepr_pred, true_and]
  exact ⟨f s, rfl, hs⟩

theorem ofStateRel.get_StateT (J : Cσ → Aσ → Prop) :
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
variable {ERels' : Type _} [CompleteLattice ERels']
  [EPostsConcretization (Cσ → Prop) Prop CEPosts CEPosts ERels'] {E : ERels'}

omit [Monad m] in
theorem purify.run_StateT (c : StateT Cσ m CV) (s₀ : Cσ)
    (hE : ∀ Ea : CEPosts, Ea ⊑ EPostsConcretization.ePosts (Distillery.purify Cσ) E Ea) :
    (fun s => s = s₀) ⊑ wrp (Distillery.purify Cσ) c (c.run s₀) purifyRel E := by
  refine wrp_intro fun Qa Ea s hs => ?_
  simp only [meet_apply, meet_prop_eq_and, purify_pred] at hs
  obtain ⟨rfl, h⟩ := hs
  rw [purify_post, StateT.wp_apply_eq]
  exact WP.wp_mono (x := c.run s) (fun _ h => h) (hE Ea) h

end

theorem ofStateRel.refl {CProg : Type _} [WP CProg CV (Cσ → Prop) EStack⟨⟩] (P : Cσ → Prop)
    (c : CProg) (E : EStack⟨⟩) :
    P ⊑ wrp (ofStateRel (Eq : Cσ → Cσ → Prop)) c c (fun cv av => ⌜cv = av⌝) E := by
  refine wrp_intro fun Q E s hs => ?_
  simp only [meet_apply, meet_prop_eq_and, ofStateRel_pred] at hs
  obtain ⟨-, _, rfl, h⟩ := hs
  refine WP.wp_mono_post (x := c) ?_ s h
  intro cv s' hq
  simp only [Concretization.post_eq, ofStateRel_pred]
  exact ⟨s', rfl, hq⟩

end Distillery.Spec
