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

theorem Refinement.le_wrp_of_pre {P' : CPred} (h : ⦃P'⦄ c ⪯[γ] a ⦃Q; E⦄) (hP : P ⊑ P') :
    P ⊑ wrp γ c a Q E :=
  PartialOrder.rel_trans hP h.le_wrp

theorem Refinement.transport [Heyting CPred] {Pa : APred} {Qa : AVal → APred} {Ea : AEPosts}
    (h : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄) (ha : Triple a Pa Qa Ea) :
    Triple c (P ⊓ γ.pred Pa) (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea) :=
  ⟨PartialOrder.rel_trans (meet_mono_right (γ.pred_mono ha.le_wp)) (wrp_transport h.le_wrp Qa Ea)⟩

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

end Comp

/-! ## Dropping the state -/

end Distillery
