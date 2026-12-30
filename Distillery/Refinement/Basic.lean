module

public import Distillery.WRP
public import Distillery.WPCont

/-!
# Refinement

`⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` states that under the precondition `P`, the concrete program `c` refines the
abstract program `a`, relating returned values by `Q` and thrown values by `E`.
`⦃P⦄ c ⪯[γ] a ⦃Q⦄` sets `E := ⊥`. The triple is `P ⊑ wrp γ c a Q E`, where `wrp` is defined by `wp`
of `Std.WP`: every Hoare triple of `a` transports to `c`.

`Refinement.transport` turns the triple `⦃Pa⦄ a ⦃Qa; Ea⦄` into
`⦃P ⊓ γ.pred Pa⦄ c ⦃γ.post Q Qa; ePosts γ E Qa Ea⦄`. `Refinement.bind` composes the refinements of
the two programs of a bind, and `Refinement.comp` composes `c ⪯[γ₁] b` and `b ⪯[γ₂] a` to
`c ⪯[γ₁.comp γ₂] a`. `Refinement.withInv_iff` moves the invariant `I` of `γ.withInv I` into the
precondition and into the relations `Q` and `E`. `Refinement.fail` refines every concrete program by
an abstract program whose `wp` is `⊥`.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

/-- The refinement triple `P ⊑ wrp γ c a Q E`, written `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`. -/
structure Refinement {CProg AProg : Type _} {CVal AVal : Type _}
    {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
    [CompleteLattice AEPosts]
    (c : CProg) (a : AProg)
    [WP CProg CVal CPred CEPosts] [WP AProg AVal APred AEPosts]
    (γ : Concretization CPred APred)
    [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
    (P : CPred) (Q : CVal → AVal → CPred) (E : ERels) : Prop where
  intro ::
  /-- The precondition entails the weakest refinement precondition. -/
  le_wrp : P ⊑ wrp γ c a Q E

/-- The triple without an exception relation. `E` is `⊥`. -/
scoped syntax:lead atomic("⦃ " term " ⦄ " term:max " ⪯[") term "] " term:max
  " ⦃ " term " ⦄" : term

@[inherit_doc Refinement]
scoped syntax:lead atomic("⦃ " term " ⦄ " term:max " ⪯[") term "] " term:max
  " ⦃ " term "; " term " ⦄" : term

scoped macro_rules
  | `(⦃ $P ⦄ $c ⪯[$γ] $a ⦃ $Q ⦄) => `(Refinement $c $a $γ $P $Q Lean.Order.bot)
  | `(⦃ $P ⦄ $c ⪯[$γ] $a ⦃ $Q; $E ⦄) => `(Refinement $c $a $γ $P $Q $E)

@[scoped app_unexpander Refinement] meta def unexpandRefinement : Lean.PrettyPrinter.Unexpander
  | `($_ $c $a $γ $P $Q $E) => `(⦃ $P ⦄ $c ⪯[$γ] $a ⦃ $Q; $E ⦄)
  | _ => throw ()

section
variable {CProg AProg : Type _} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]

variable {γ : Concretization CPred APred} {P : CPred}
  {c : CProg} {a : AProg} {Q : CVal → AVal → CPred} {E : ERels}

theorem Refinement.conseq {P' : CPred} {Q' : CVal → AVal → CPred} {E' : ERels}
    (h : ⦃P'⦄ c ⪯[γ] a ⦃Q'; E'⦄) (hP : P ⊑ P') (hQ : Q' ⊑ Q) (hE : E' ⊑ E) :
    ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_trans hP (PartialOrder.rel_trans h.le_wrp
    (PartialOrder.rel_trans (wrp_mono_post hQ) (wrp_mono_epost hE)))⟩

theorem Refinement.weaken_pre {P' : CPred} (h : ⦃P'⦄ c ⪯[γ] a ⦃Q; E⦄) (hP : P ⊑ P') :
    ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ :=
  h.conseq hP PartialOrder.rel_refl PartialOrder.rel_refl

theorem Refinement.transport [Heyting CPred] {Pa : APred} {Qa : AVal → APred} {Ea : AEPosts}
    (h : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄) (ha : ⦃Pa⦄ a ⦃Qa; Ea⦄) :
    ⦃P ⊓ γ.pred Pa⦄ c ⦃γ.post Q Qa; EPostsConcretization.ePosts γ E Qa Ea⦄ :=
  ⟨PartialOrder.rel_trans (meet_mono_right (γ.pred_mono ha.le_wp)) (wrp_transport h.le_wrp Qa Ea)⟩

theorem Refinement.withInv_iff [Heyting CPred] {I : CPred} {opE : CPred → ERels → ERels}
    [EPostsConcretization.WithInv CPred APred AVal CEPosts AEPosts opE] :
    (⦃P⦄ c ⪯[γ.withInv I] a ⦃Q; E⦄) ↔ ⦃I ⊓ P⦄ c ⪯[γ] a ⦃fun cv av => I ⊓ Q cv av; opE I E⦄ := by
  have hl {X Y : CPred} : P ⊓ (I ⊓ X) ⊑ Y ↔ (I ⊓ P) ⊓ X ⊑ Y := by
    refine ⟨PartialOrder.rel_trans ?_, PartialOrder.rel_trans ?_⟩
    · exact le_meet _ _ _ (PartialOrder.rel_trans (meet_le_left _ _) (meet_le_right _ _))
        (meet_mono_left (meet_le_left _ _))
    · exact le_meet _ _ _
        (le_meet _ _ _ (PartialOrder.rel_trans (meet_le_right _ _) (meet_le_left _ _)) (meet_le_left _ _))
        (PartialOrder.rel_trans (meet_le_right _ _) (meet_le_right _ _))
  constructor <;> intro h <;> refine ⟨wrp_intro fun Qa Ea => ?_⟩ <;>
    have h' := wrp_transport h.le_wrp Qa Ea
  · rwa [γ.withInv_post, EPostsConcretization.WithInv.ePosts_withInv (opE := opE),
      Concretization.withInv_pred, hl] at h'
  · rwa [γ.withInv_post, EPostsConcretization.WithInv.ePosts_withInv (opE := opE),
      Concretization.withInv_pred, hl]

theorem Refinement.fail (hγ : γ.pred ⊥ = ⊥) (ha : ∀ Qa Ea, wp a Qa Ea = ⊥) :
    ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ :=
  ⟨wrp_intro fun Qa Ea => by
    rw [ha, hγ]
    exact PartialOrder.rel_trans (meet_le_right _ _) (bot_le _)⟩

end

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u} {CV AV CV₂ AV₂ : Type w}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem Refinement.pure_pure {P : CPred} {Q : CV → AV → CPred} {E : ERels}
    {cv : CV} {av : AV} (h : P ⊑ Q cv av) : ⦃P⦄ (pure cv : CM CV) ⪯[γ] (pure av : AM AV) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_trans h (wrp_pure cv av)⟩

end

theorem Refinement.bind {CM AM : Type w → Type v} {CPred APred : Type w}
    {CEPosts AEPosts : Type w'} {ERels : Type u} {ERels' : Type u'} {CV AV CV₂ AV₂ : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
    [CompleteLattice AEPosts] [MonadicWP CM CPred CEPosts] [MonadicWP AM APred AEPosts]
    [CompleteLattice ERels] [CompleteLattice ERels'] {γ : Concretization CPred APred} {P : CPred}
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {R : CV → AV → CPred} {Q : CV₂ → AV₂ → CPred} {E : ERels'} {opE : ERels' → ERels}
    [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels']
    [EPostsConcretization.OnBind CPred APred AV AV₂ CEPosts AEPosts opE]
    [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] [Heyting CPred]
    (h₁ : ⦃P⦄ c₁ ⪯[γ] a₁ ⦃R; opE E⦄)
    (h₂ : ∀ cv av, ⦃R cv av⦄ (c₂ cv) ⪯[γ] (a₂ av) ⦃Q; E⦄) :
    ⦃P⦄ (c₁ >>= c₂) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_trans h₁.le_wrp
    (PartialOrder.rel_trans (wrp_mono_post fun cv av => (h₂ cv av).le_wrp)
      (wrp_bind_of_le fun Qa Ea => EPostsConcretization.OnBind.ePosts_le γ E _ Qa Ea))⟩

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u} {CV AV CV₂ AV₂ : Type w}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

omit [Monad AM] [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] in
theorem Refinement.bind_assoc [LawfulMonad CM] {CV₃ : Type w} {c₁ : CM CV}
    {c₂ : CV → CM CV₂} {c₃ : CV₂ → CM CV₃}
    {a : AM AV} {Q : CV₃ → AV → CPred} {E : ERels} :
    ⦃wrp γ (c₁ >>= (c₂ >=> c₃)) a Q E⦄ ((c₁ >>= c₂) >>= c₃) ⪯[γ] a ⦃Q; E⦄ := by
  rw [LawfulMonad.bind_assoc]
  exact ⟨PartialOrder.rel_refl⟩

end

/-! ## Stutter steps

A concrete step with no abstract counterpart is a stutter step: it keeps every assertion
`γ.pred X`. In `Refinement.stutter`, the step `c₁` precedes the refinement of `c₂` by `a`. In
`Refinement.stutter_pure`, the step `c` returns a value that `pure av` relates to by `R`. -/

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u} {CV AV CV₂ : Type w}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts] [CompleteLattice ERels]
  [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred} {P : CPred} {E : ERels}

theorem Refinement.stutter [Monad CM] [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
    [Heyting CPred] {AProg : Type _} [WP AProg AV APred AEPosts] {c₁ : CM CV} {c₂ : CV → CM CV₂}
    {a : AProg} {R : CV → CPred} {Q : CV₂ → AV → CPred}
    (h₁ : ∀ X, ⦃P ⊓ γ.pred X⦄ c₁ ⦃fun v => R v ⊓ γ.pred X⦄)
    (h₂ : ∀ v, ⦃R v⦄ (c₂ v) ⪯[γ] a ⦃Q; E⦄) :
    ⦃P⦄ (c₁ >>= c₂) ⪯[γ] a ⦃Q; E⦄ :=
  ⟨wrp_intro fun Qa Ea => PartialOrder.rel_trans (h₁ (wp a Qa Ea)).le_wp <|
    PartialOrder.rel_trans
      (WP.wp_mono (x := c₁) (fun v => wrp_transport (h₂ v).le_wrp Qa Ea) (bot_le _))
      (MonadicWP.wp_wp_le_wp_bind c₁ c₂ _ _)⟩

theorem Refinement.stutter_pure [Monad AM] [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
    {CProg : Type _} {CVal : Type _} [WP CProg CVal CPred CEPosts] {c : CProg} {av : AV}
    {R : CVal → AV → CPred}
    (h : ∀ X, ⦃P ⊓ γ.pred X⦄ c ⦃fun v => R v av ⊓ γ.pred X⦄) :
    ⦃P⦄ c ⪯[γ] (pure av : AM AV) ⦃R; E⦄ :=
  ⟨wrp_intro fun Qa Ea => by
    rw [MonadicWP.wp_pure_eq]
    exact PartialOrder.rel_trans (h (Qa av)).le_wp (WP.wp_mono (x := c)
      (fun v => le_iSup (fun av' => R v av' ⊓ γ.pred (Qa av')) av) (bot_le _))⟩

end

section
variable {CProg : Type _} {AProg : Type v} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [CCPO AProg] [WP AProg AVal APred AEPosts] [WPCont AProg]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem Refinement.admissible [Heyting CPred] [PreservesSup' γ.pred]
    (P : CPred) (c : CProg) (Q : CVal → AVal → CPred) (E : ERels) :
    admissible fun a : AProg => ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ := by
  refine admissible_iff.mpr fun ch hch hall => ?_
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans (meet_mono_right (γ.pred_mono (WPCont.wp_csup hch Qa Ea))) ?_
  refine PartialOrder.rel_trans (meet_mono_right (PreservesSup'.map_iSup_le γ.pred _)) ?_
  refine PartialOrder.rel_trans (meet_iSup_le _ _) ?_
  exact iSup_le _ _ fun a => wrp_transport (hall a.1 a.2).le_wrp Qa Ea

end

/-! ## Composition of refinements -/

section Comp
universe u₁ u₂

variable {CProg BProg AProg : Type _} {CVal BVal AVal : Type _}
  {CPred BPred APred : Type w} {CEPosts BEPosts AEPosts : Type w'}
  {ERels₁ : Type u₁} {ERels₂ : Type u₂} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice BPred] [CompleteLattice APred]
  [CompleteLattice CEPosts] [CompleteLattice BEPosts] [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [WP BProg BVal BPred BEPosts] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels₁] [EPostsConcretization CPred BPred BVal CEPosts BEPosts ERels₁]
  [CompleteLattice ERels₂] [EPostsConcretization BPred APred AVal BEPosts AEPosts ERels₂]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
  [Heyting BPred] [Heyting CPred]

theorem Refinement.comp
    {γ₁ : Concretization CPred BPred} {γ₂ : Concretization BPred APred}
    {Q₁ : CVal → BVal → CPred} {Q₂ : BVal → AVal → BPred} {Q : CVal → AVal → CPred}
    {E₁ : ERels₁} {E₂ : ERels₂} {E : ERels} {P : CPred} {P_B : BPred}
    {c : CProg} {b : BProg} {a : AProg}
    (hQ : ∀ Qa : AVal → APred, γ₁.post Q₁ (γ₂.post Q₂ Qa) ⊑ (γ₁.comp γ₂).post Q Qa)
    (hE : ∀ (Qa : AVal → APred) (Ea : AEPosts), EPostsConcretization.ePosts (CEPosts := CEPosts) γ₁ E₁
        (γ₂.post Q₂ Qa) (EPostsConcretization.ePosts (CEPosts := BEPosts) γ₂ E₂ Qa Ea)
      ⊑ EPostsConcretization.ePosts (CEPosts := CEPosts) (γ₁.comp γ₂) E Qa Ea)
    (hP : ∀ X, P ⊓ γ₁.pred X ⊑ γ₁.pred (P_B ⊓ X))
    (h₂ : ⦃P_B⦄ b ⪯[γ₂] a ⦃Q₂; E₂⦄) (h₁ : ⦃P⦄ c ⪯[γ₁] b ⦃Q₁; E₁⦄) :
    ⦃P⦄ c ⪯[γ₁.comp γ₂] a ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  have hb := wrp_transport h₂.le_wrp Qa Ea
  have hc := wrp_transport h₁.le_wrp (γ₂.post Q₂ Qa)
    (EPostsConcretization.ePosts (CEPosts := BEPosts) γ₂ E₂ Qa Ea)
  refine PartialOrder.rel_trans
    (le_meet _ _ _ (meet_le_left _ _)
      (PartialOrder.rel_trans (hP (γ₂.pred (wp a Qa Ea))) (γ₁.pred_mono hb))) ?_
  exact PartialOrder.rel_trans hc (WP.wp_mono (hQ Qa) (hE Qa Ea))

end Comp

end Distillery
