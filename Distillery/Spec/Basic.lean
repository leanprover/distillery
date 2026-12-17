import Distillery.Refinement

/-!
# Specs for every concretization

A stutter step `c₁` is a concrete step without an abstract counterpart. `Spec.bind_stutter` relates
`c₁ >>= c₂` to an abstract program `a` when `c₁` keeps every concretized abstract assertion and
`c₂ v` refines `a`. For every abstract assertion `Pa`, the precondition asks: if `γ.pred Pa` holds
before `c₁`, then `γ.pred Pa` and the refinement of `a` by `c₂ v` hold after `c₁`.

Example. Under `ofStateRepr f` over `StateT Cσ m`, `γ.pred Pa s = Pa (f s)`. A step `c₁` that keeps
`f s` satisfies the precondition for every `Pa` (`Spec.ofStateRepr.bind_stutter_StateT`).

`Spec.bind_stutter_of_inv` splits the precondition into the invariant `hinv` of `c₁` and the
precondition `wp c₁ (fun v => wrp γ (c₂ v) a Q E) E'`, for a conjunctive `wp c₁`.

The exception postcondition `E'` of `c₁` is below the concrete exception postcondition of `E` for
every abstract `Ea`. `E' := ⊥` fits a `c₁` that does not throw.
-/

open Std.WP Lean.Order

namespace Distillery.Spec

universe u v w w'

section
variable {CM : Type w → Type v} {AProg : Type _} {AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [Monad CM] [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
  {γ : Concretization CPred APred} {CV CV₂ : Type w}
  {c₁ : CM CV} {c₂ : CV → CM CV₂} {a : AProg} {Q : CV₂ → AVal → CPred} {E : ERels}
  {E' : CEPosts}

theorem bind_stutter [Heyting CPred]
    (hE : ∀ Ea : AEPosts, E' ⊑ EPostsConcretization.ePosts γ E Ea) :
    (⨅ Pa : APred, γ.pred Pa ⇨ wp c₁ (fun v => wrp γ (c₂ v) a Q E ⊓ γ.pred Pa) E') ⊑
      wrp γ (c₁ >>= c₂) a Q E := by
  refine wrp_intro fun Qa Ea => ?_
  refine PartialOrder.rel_trans (meet_le_of_le_himp (iInf_le _ (wp a Qa Ea))) ?_
  refine PartialOrder.rel_trans
    (WP.wp_mono (x := c₁) (fun v => wrp_transport PartialOrder.rel_refl Qa Ea) (hE Ea)) ?_
  exact MonadicWP.wp_wp_le_wp_bind c₁ c₂ _ _

theorem bind_stutter_of_inv [Heyting CPred] [WP.IsConjunctive c₁]
    (hinv : ∀ Pa : APred, γ.pred Pa ⊑ wp c₁ (fun _ => γ.pred Pa) ⊤)
    (hE : ∀ Ea : AEPosts, E' ⊑ EPostsConcretization.ePosts γ E Ea) :
    wp c₁ (fun v => wrp γ (c₂ v) a Q E) E' ⊑ wrp γ (c₁ >>= c₂) a Q E := by
  refine PartialOrder.rel_trans (le_iInf _ _ fun Pa => le_himp ?_) (bind_stutter hE)
  refine PartialOrder.rel_trans (meet_mono_right (hinv Pa)) ?_
  refine PartialOrder.rel_trans
    (PredTrans.IsConjunctive.meet_apply_le (pt := WP.trans c₁) _ _ E' ⊤) ?_
  exact WP.wp_mono (x := c₁) (fun v => PartialOrder.rel_of_eq (meet_apply _ _ v))
    (meet_top_le_of_le PartialOrder.rel_refl)

end

end Distillery.Spec

/-! ## Consequence

The names follow `Std.WP.Triple.iff_conseq`, `Std.WP.Triple.entails_wp_of_pre` and
`Std.WP.WP.wp_mono`.
-/

namespace Distillery

universe u w w'

section
variable {CProg AProg : Type _} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
  {γ : Concretization CPred APred} {c : CProg} {a : AProg}
  {P P' : CPred} {Q Q' : CVal → AVal → CPred} {E E' : ERels}

theorem wrp_mono (hQ : Q ⊑ Q') (hE : E ⊑ E') : wrp γ c a Q E ⊑ wrp γ c a Q' E' :=
  PartialOrder.rel_trans (wrp_mono_post hQ) (wrp_mono_erel hE)

theorem wrp_mono_epost (hE : E ⊑ E') : wrp γ c a Q E ⊑ wrp γ c a Q E' :=
  wrp_mono_erel hE

namespace Refinement

theorem iff : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ ↔ P ⊑ wrp γ c a Q E :=
  ⟨fun h => h.le_wrp, fun h => ⟨h⟩⟩

theorem iff_conseq : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ ↔
    ∀ P' Q', P' ⊑ P → Q ⊑ Q' → P' ⊑ wrp γ c a Q' E :=
  ⟨fun h _ _ hP hQ => PartialOrder.rel_trans hP (PartialOrder.rel_trans h.le_wrp (wrp_mono_post hQ)),
    fun h => ⟨h _ _ PartialOrder.rel_refl fun _ _ => PartialOrder.rel_refl⟩⟩

theorem entails_wrp_of_pre_post (h : ⦃P'⦄ c ⪯[γ] a ⦃Q'; E⦄) (hP : P ⊑ P') (hQ : Q' ⊑ Q) :
    P ⊑ wrp γ c a Q E :=
  iff_conseq.mp h _ _ hP hQ

theorem entails_wrp_of_pre (h : ⦃P'⦄ c ⪯[γ] a ⦃Q; E⦄) (hP : P ⊑ P') : P ⊑ wrp γ c a Q E :=
  iff_conseq.mp h _ _ hP fun _ _ => PartialOrder.rel_refl

theorem entails_wrp_of_post (h : ⦃P⦄ c ⪯[γ] a ⦃Q'; E⦄) (hQ : Q' ⊑ Q) : P ⊑ wrp γ c a Q E :=
  iff_conseq.mp h _ _ PartialOrder.rel_refl hQ

end Refinement

end

end Distillery
