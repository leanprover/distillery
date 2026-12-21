import Distillery.WRP
import Distillery.WPCont

/-!
# Refinement

`Refinement c a γ P Q E` states `P ⊑ wrp γ c a Q E`: under the precondition `P`, the concrete
program `c` refines the abstract program `a`. The notation is `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`, and
`⦃P⦄ c ⪯[γ] a ⦃Q⦄` sets `E := ⊥`.

`Refinement.transport` turns a Hoare triple `Triple a Pa Qa Ea` about the abstract program into
the Hoare triple `Triple c (P ⊓ γ.pred Pa) (γ.post Q Qa) (ePosts γ E Ea)` about the concrete
program.

`Refinement.bind` composes a triple for the first program, with the return relation `R`, and
triples for the continuations under `R`. `Refinement.pure_pure` relates `pure cv` to `pure av` under
every precondition that entails `Q cv av`.
-/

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

@[scoped app_unexpander Refinement] def unexpandRefinement : Lean.PrettyPrinter.Unexpander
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

theorem Refinement.le_wrp_of_pre_post {P' : CPred} {Q' : CVal → AVal → CPred}
    (h : ⦃P'⦄ c ⪯[γ] a ⦃Q'; E⦄) (hP : P ⊑ P') (hQ : ∀ cv av, Q' cv av ⊑ Q cv av) :
    P ⊑ wrp γ c a Q E :=
  PartialOrder.rel_trans hP (PartialOrder.rel_trans h.le_wrp (wrp_mono_post hQ))

theorem Refinement.le_wrp_of_pre {P' : CPred} (h : ⦃P'⦄ c ⪯[γ] a ⦃Q; E⦄) (hP : P ⊑ P') :
    P ⊑ wrp γ c a Q E :=
  PartialOrder.rel_trans hP h.le_wrp

theorem Refinement.le_wrp_of_post {Q' : CVal → AVal → CPred} (h : ⦃P⦄ c ⪯[γ] a ⦃Q'; E⦄)
    (hQ : ∀ cv av, Q' cv av ⊑ Q cv av) : P ⊑ wrp γ c a Q E :=
  PartialOrder.rel_trans h.le_wrp (wrp_mono_post hQ)

theorem Refinement.of_prop {p : Prop} (h : p → ⦃(⊤ : CPred)⦄ c ⪯[γ] a ⦃Q; E⦄) :
    ⦃(⌜p⌝ : CPred)⦄ c ⪯[γ] a ⦃Q; E⦄ :=
  ⟨CompleteLattice.ofProp_le _ _ fun hp => (h hp).le_wrp⟩

theorem Refinement.ite {cond : Prop} [Decidable cond] {c₁ c₂ : CProg} {a₁ a₂ : AProg}
    (h₁ : ⦃P⦄ c₁ ⪯[γ] a₁ ⦃Q; E⦄) (h₂ : ⦃P⦄ c₂ ⪯[γ] a₂ ⦃Q; E⦄) :
    ⦃P⦄ (if cond then c₁ else c₂) ⪯[γ] (if cond then a₁ else a₂) ⦃Q; E⦄ := by
  by_cases hc : cond <;> simp only [hc, ite_true, ite_false] <;> assumption

theorem Refinement.transport [Heyting CPred] {Pa : APred} {Qa : AVal → APred} {Ea : AEPosts}
    (h : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄) (ha : Triple a Pa Qa Ea) :
    Triple c (P ⊓ γ.pred Pa) (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea) :=
  ⟨PartialOrder.rel_trans (meet_mono_right (γ.pred_mono ha.le_wp)) (wrp_transport h.le_wrp Qa Ea)⟩

theorem Refinement.conj_wp [Heyting CPred] [WP.IsConjunctive c]
    {R : CVal → CPred} (h : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄) (hw : P ⊑ wp c R ⊥) :
    ⦃P⦄ c ⪯[γ] a ⦃fun cv av => Q cv av ⊓ R cv; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  have h1 : P ⊓ γ.pred (wp a Qa Ea) ⊑
      wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea) ⊓
        wp c R (EPostsConcretization.ePosts γ E Qa Ea) :=
    le_meet _ _ _ (wrp_transport h.le_wrp Qa Ea)
      (PartialOrder.rel_trans (meet_le_left _ _) (WP.wp_mono_bot_le c R _ hw))
  refine PartialOrder.rel_trans h1 ?_
  refine PartialOrder.rel_trans
    (PredTrans.IsConjunctive.meet_apply_le (pt := WP.trans c) (γ.post Q Qa) R
      (EPostsConcretization.ePosts γ E Qa Ea) (EPostsConcretization.ePosts γ E Qa Ea)) ?_
  refine WP.wp_mono (x := c) ?_ (meet_le_left _ _)
  intro cv
  rw [meet_apply]
  refine PartialOrder.rel_trans meet_le_comm ?_
  refine PartialOrder.rel_trans
    (meet_iSup_le (R cv) fun av => Q cv av ⊓ γ.pred (Qa av)) ?_
  refine iSup_le _ _ fun av => ?_
  refine PartialOrder.rel_trans ?_ (le_iSup (fun av => (Q cv av ⊓ R cv) ⊓ γ.pred (Qa av)) av)
  exact le_meet _ _ _
    (le_meet _ _ _
      (PartialOrder.rel_trans (meet_le_right _ _) (meet_le_left _ _)) (meet_le_left _ _))
    (PartialOrder.rel_trans (meet_le_right _ _) (meet_le_right _ _))

end

section
variable {CProg : Type _} {AProg : Type v} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [CCPO AProg] [WP AProg AVal APred AEPosts] [WPCont AProg]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem Refinement.admissible [Heyting CPred]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (P : CPred) (c : CProg) (Q : CVal → AVal → CPred) (E : ERels) :
    admissible fun a : AProg => ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ := by
  intro ch hch hall
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans (meet_mono_right (γ.pred_mono (WPCont.wp_csup hch Qa Ea))) ?_
  refine PartialOrder.rel_trans (meet_mono_right (hγ _ _)) ?_
  refine PartialOrder.rel_trans (meet_iSup_le _ _) ?_
  exact iSup_le _ _ fun a => wrp_transport (hall a.1 a.2).le_wrp Qa Ea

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
    {CEPosts AEPosts : Type w'} {ERels : Type u} {CV AV CV₂ AV₂ : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
    [CompleteLattice AEPosts] [MonadicWP CM CPred CEPosts] [MonadicWP AM APred AEPosts]
    [CompleteLattice ERels] {γ : Concretization CPred APred} {P : CPred}
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {R : CV → AV → CPred} {Q : CV₂ → AV₂ → CPred} {E : ERels}
    [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels]
    (h₁ : ⦃P⦄ c₁ ⪯[γ] a₁ ⦃R; E⦄)
    (h₂ : ∀ cv av, ⦃R cv av⦄ (c₂ cv) ⪯[γ] (a₂ av) ⦃Q; E⦄)
    [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] [Heyting CPred]
    [EPostsConcretization.PostFree CPred APred AV AV₂ CEPosts AEPosts E] :
    ⦃P⦄ (c₁ >>= c₂) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_trans h₁.le_wrp
    (PartialOrder.rel_trans (wrp_mono_post fun cv av => (h₂ cv av).le_wrp) RefSpec.bind)⟩

theorem Refinement.bind_exit {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'}
    {A : Type (max w w')} {ERels : Type u} {εc CV AV CV₂ AV₂ : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
    [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    [EPostsConcretization CPred APred AV₂ C A ERels]
    {γ : Concretization CPred APred} [Heyting CPred] {P : CPred}
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {R : CV → AV → CPred} {Q : CV₂ → AV₂ → CPred} {E : (εc → AV₂ → CPred) × ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ C A E.2]
    (h₁ : ⦃P⦄ c₁ ⪯[γ] a₁ ⦃R; ((⊥, E.2) : (εc → AV → CPred) × ERels)⦄)
    (h₂ : ∀ cv av, ⦃R cv av⦄ (c₂ cv) ⪯[γ] (a₂ av) ⦃Q; E⦄) :
    ⦃P⦄ (c₁ >>= c₂) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_trans h₁.le_wrp
    (PartialOrder.rel_trans (wrp_mono_post fun cv av => (h₂ cv av).le_wrp) RefSpec.bind_exit)⟩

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
    {f₁ : CVal → BVal} {f₂ : BVal → AVal} {E₁ : ERels₁} {E₂ : ERels₂} {E : ERels}
    {P : CPred} {P_B : BPred}
    {c : CProg} {b : BProg} {a : AProg}
    (hE : ∀ (Qa : AVal → APred) (Ea : AEPosts), EPostsConcretization.ePosts (CEPosts := CEPosts) γ₁ E₁
        (γ₂.post (fun bv av => ⌜f₂ bv = av⌝) Qa)
        (EPostsConcretization.ePosts (CEPosts := BEPosts) γ₂ E₂ Qa Ea)
      = EPostsConcretization.ePosts (CEPosts := CEPosts) (γ₁.comp γ₂) E Qa Ea)
    (hP : ∀ X, P ⊓ γ₁.pred X ⊑ γ₁.pred (P_B ⊓ X))
    (h₂ : ⦃P_B⦄ b ⪯[γ₂] a ⦃fun bv av => ⌜f₂ bv = av⌝; E₂⦄)
    (h₁ : ⦃P⦄ c ⪯[γ₁] b ⦃fun cv bv => ⌜f₁ cv = bv⌝; E₁⦄) :
    ⦃P⦄ c ⪯[γ₁.comp γ₂] a ⦃fun cv av => ⌜f₂ (f₁ cv) = av⌝; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  have hb := wrp_transport h₂.le_wrp Qa Ea
  have hc := wrp_transport h₁.le_wrp (γ₂.post (fun bv av => ⌜f₂ bv = av⌝) Qa)
    (EPostsConcretization.ePosts (CEPosts := BEPosts) γ₂ E₂ Qa Ea)
  rw [hE Qa Ea] at hc
  refine PartialOrder.rel_trans
    (le_meet _ _ _ (meet_le_left _ _)
      (PartialOrder.rel_trans (hP (γ₂.pred (wp a Qa Ea))) (γ₁.pred_mono hb))) ?_
  refine PartialOrder.rel_trans hc ?_
  refine WP.wp_mono_post (x := c) fun cv => ?_
  simp only [Concretization.post_eq, Concretization.comp, Function.comp]
  exact PartialOrder.rel_refl

theorem Refinement.comp_le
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

theorem Concretization.meet_pred_le_pred_top_meet {CPred BPred : Type w}
    [CompleteLattice CPred] [CompleteLattice BPred] (γ : Concretization CPred BPred) (P : CPred)
    (X : BPred) :
    P ⊓ γ.pred X ⊑ γ.pred (⊤ ⊓ X) :=
  PartialOrder.rel_trans (meet_le_right _ _)
    (γ.pred_mono (le_meet _ _ _ (le_top _) PartialOrder.rel_refl))

end Comp

/-! ## Dropping the state -/

theorem Refinement.dropState {CProg σ α : Type} [WP CProg α (σ → Prop) EStack⟨⟩]
    (c : CProg) (v : α) (w : σ)
    (hc : ∀ (Q : α → σ → Prop) (E : EStack⟨⟩), (fun _ => Q v w) ⊑ wp c Q E) :
    ⦃(⊤ : σ → Prop)⦄ c ⪯[Concretization.dropState] (Pure.pure (v, w) : Id (α × σ)) ⦃dropStateRel⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  rw [Concretization.dropState_post]
  refine PartialOrder.rel_trans (meet_le_right _ _) ?_
  refine PartialOrder.rel_trans ?_ (hc (fun cv s => Qa (cv, s)) _)
  exact le_of_forall_le fun s => PartialOrder.rel_refl

end Distillery
