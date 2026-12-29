module

public import Distillery.Refinement.Basic
public import Distillery.PureRefinement.Basic
public import Distillery.Tactic.Distill.Shim

/-!
# Specs of the monad operations

The module states and registers the `@[distill]` specs of `pure`, `bind`, `>=>`, `throw` and
`tryCatch`, and registers the `@[distill_pure]` rule `PureRefinement.punit` of `PUnit.unit`.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

attribute [distill_pure] PureRefinement.punit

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

@[distill low] theorem RefSpec.pure {cv : CV} {av : AV} {P : Prop} {R : CV → AV → Prop}
    (_h : PureRefinement cv av P R) (_hP : P) {Q : CV → AV → CPred} {E : ERels} :
    ⦃Q cv av⦄ (pure cv : CM CV) ⪯[γ] (pure av : AM AV) ⦃Q; E⦄ :=
  Refinement.pure_pure PartialOrder.rel_refl

@[distill 500] theorem RefSpec.pure_forInStep {βc βa : Type w}
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels]
    {Q : ForInStep βc → ForInStep βa → CPred} {E : ERels} (c : ForInStep βc) (a : ForInStep βa) :
    ⦃Q c a⦄ (Pure.pure c : CM (ForInStep βc)) ⪯[γ] (Pure.pure a : AM (ForInStep βa)) ⦃Q; E⦄ :=
  Refinement.pure_pure PartialOrder.rel_refl

@[distill] theorem RefSpec.bind [Heyting CPred]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels]
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {Q : CV₂ → AV₂ → CPred} {E : ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ CEPosts AEPosts E] :
    ⦃wrp γ c₁ a₁ (fun cv av => wrp γ (c₂ cv) (a₂ av) Q E) E⦄
      (c₁ >>= c₂) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ :=
  Refinement.bind ⟨PartialOrder.rel_refl⟩ fun _ _ => ⟨PartialOrder.rel_refl⟩

@[distill] theorem RefSpec.kleisli [Heyting CPred]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels]
    {CV₃ : Type w}
    {c₂ : CV → CM CV₂} {c₃ : CV₂ → CM CV₃} {x : CV} {a₁ : AM AV} {a₂ : AV → AM AV₂}
    {Q : CV₃ → AV₂ → CPred} {E : ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ CEPosts AEPosts E] :
    ⦃wrp γ (c₂ x) a₁ (fun cv av => wrp γ (c₃ cv) (a₂ av) Q E) E⦄
      ((c₂ >=> c₃) x) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ :=
  RefSpec.bind

end

/-! ## Invariants

`RefSpec.withInv` lifts every spec under `γ` to `γ.withInv I`. The command
`open scoped Distillery.WithInv` registers it with the priority 900. The specs of the control flow,
such as `bind` and the loops, have a priority above 900 and hold for every concretization, so
`distill` keeps `γ.withInv I` through the control flow. The specs of `pure` and `throw` have a
priority below 900, so the invariant `I` is a hypothesis of their goals. -/

theorem RefSpec.withInv {CProg AProg : Type _} {CV AV : Type _} {CPred APred : Type w}
    {CEPosts AEPosts : Type w'} {ERels : Type u} [CompleteLattice CPred] [CompleteLattice APred]
    [CompleteLattice CEPosts] [CompleteLattice AEPosts] [WP CProg CV CPred CEPosts]
    [WP AProg AV APred AEPosts] [CompleteLattice ERels]
    [EPostsConcretization CPred APred AV CEPosts AEPosts ERels] [Heyting CPred]
    {γ : Concretization CPred APred} {I : CPred} {c : CProg} {a : AProg} {Q : CV → AV → CPred}
    {E : ERels} {opE : CPred → ERels → ERels}
    [EPostsConcretization.WithInv CPred APred AV CEPosts AEPosts opE] :
    ⦃I ⇨ wrp γ c a (fun cv av => I ⊓ Q cv av) (opE I E)⦄ c ⪯[γ.withInv I] a ⦃Q; E⦄ :=
  Refinement.withInv_iff.mpr
    ⟨PartialOrder.rel_trans meet_le_comm (meet_le_of_le_himp PartialOrder.rel_refl)⟩

namespace WithInv
attribute [scoped distill 900] RefSpec.withInv
end WithInv

/-! ## The exit layer

A layer `εc` that only the concrete program has returns its exceptions as abstract values. Its
exception relation `E.1 ec av` relates a concrete thrown value `ec` to an abstract return value
`av`. In `c₁ >>= c₂`, the program `c₁` exits under the relation `⊥`: an exit of `c₁` has no
abstract counterpart in `a₁`, whose values feed `a₂`. `RefSpec.throw_exit` exits: `throw ec`
refines `pure av` under the relation `E.1 ec av`. -/

@[distill 950] theorem RefSpec.bind_exit {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'}
    {A : Type (max w w')}
    {ERels : Type u} {εc CV AV CV₂ AV₂ : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
    [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    [EPostsConcretization CPred APred AV₂ C A ERels]
    {γ : Concretization CPred APred} [Heyting CPred]
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {Q : CV₂ → AV₂ → CPred} {E : (εc → AV₂ → CPred) × ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ C A E.2] :
    ⦃wrp γ c₁ a₁ (fun cv av => wrp γ (c₂ cv) (a₂ av) Q E) ((⊥, E.2) : (εc → AV → CPred) × ERels)⦄
      (c₁ >>= c₂) ⪯[γ] (a₁ >>= a₂) ⦃Q; E⦄ := by
  refine ⟨wrp_bind_of_le fun Qa Ea => ?_⟩
  rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
  refine Prod.mk_le _ _ _ ?_ ?_
  · intro ec
    refine iSup_le _ _ fun av => ?_
    simp only [bot_apply]
    exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)
  · exact PartialOrder.rel_of_eq (EPostsConcretization.PostFree.ePosts_eq (E := E.2) γ _ Qa Ea)

@[distill 50] theorem RefSpec.throw_exit {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'}
    {A : Type (max w w')}
    {ERels : Type u} {εc CV AV : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
    [MonadicWP CM CPred C] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    {γ : Concretization CPred APred} {Q : CV → AV → CPred} {E : (εc → AV → CPred) × ERels}
    (ec : εc) (av : AV) :
    ⦃E.1 ec av⦄ (throw ec : ExceptT εc CM CV) ⪯[γ] (Pure.pure av : AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  rw [MonadicWP.wp_pure_eq]
  refine PartialOrder.rel_trans ?_
    (MonadicWP.le_wp_throw_ExceptT_apply (m := CM) (α := CV) (post := γ.post Q Qa)
      (eposts := EPostsConcretization.ePosts γ E Qa Ea) ec)
  rw [EPostsConcretization.ePosts_cons_exit]
  exact le_iSup (fun av' => E.1 ec av' ⊓ γ.pred (Qa av')) av

/-! ## Exceptions

A `throw` discards its continuation, so `RefSpec.throw_bind_ExceptT` and `RefSpec.throw_bind_Except`
relate `throw ec >>= k` to every abstract program that `throw ec` refines. The abstract program can
also discard a continuation (`RefSpec.throw_throw_bind_ExceptT`,
`RefSpec.throw_throw_bind_Except`). -/

section
variable {CM : Type w → Type v} {CPred APred : Type w} {CEPosts : Type w'}
  {AEPosts : Type (max w w')} {ERels : Type u} {AProg : Type _} {εc CV CV₂ AV : Type w}
  [Monad CM] [LawfulMonad CM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts] [CompleteLattice ERels]
  [MonadicWP CM CPred CEPosts] [WP AProg AV APred AEPosts]
  [EPostsConcretization CPred APred AV ((εc → CPred) × CEPosts) AEPosts ERels]
  {γ : Concretization CPred APred} {Q : CV₂ → AV → CPred} {E : ERels}

@[distill high] theorem RefSpec.throw_bind_ExceptT (ec : εc) (k : CV → ExceptT εc CM CV₂) (a : AProg) :
    ⦃wrp γ (throw ec : ExceptT εc CM CV₂) a Q E⦄ (throw ec >>= k) ⪯[γ] a ⦃Q; E⦄ := by
  rw [ExceptT.bind_throw]
  exact ⟨PartialOrder.rel_refl⟩

end

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  {εc εa CV AV : Type w}
  [CompleteLattice ERels] [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}
  {Q : CV → AV → CPred} {E : (εc → εa → CPred) × ERels}

@[distill low] theorem RefSpec.throw_ExceptT (ec : εc) (ea : εa) :
    ⦃E.1 ec ea⦄ (throw ec : ExceptT εc CM CV) ⪯[γ] (throw ea : ExceptT εa AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  have ha : wp (throw ea : ExceptT εa AM AV) Qa Ea ⊑ Ea.1 ea :=
    PartialOrder.rel_of_eq <| (ExceptT.wp_apply_eq _ Qa Ea).trans <|
      MonadicWP.wp_pure_eq (m := AM) (Except.error ea) (pushExcept Qa Ea.1) Ea.2
  refine PartialOrder.rel_trans (meet_mono_right (γ.pred_mono ha)) ?_
  exact PartialOrder.rel_trans (le_iSup (fun ea' => E.1 ec ea' ⊓ γ.pred (Ea.1 ea')) ea)
    (MonadicWP.le_wp_throw_ExceptT_apply (m := CM) (α := CV) (post := γ.post Q Qa)
      (eposts := EPostsConcretization.ePosts γ E Qa Ea) ec)

@[distill 90] theorem RefSpec.throw_throw_bind_ExceptT [LawfulMonad AM] {AV₁ : Type w} (ec : εc) (ea : εa)
    (k : AV₁ → ExceptT εa AM AV) :
    ⦃E.1 ec ea⦄ (throw ec : ExceptT εc CM CV) ⪯[γ] (throw ea >>= k) ⦃Q; E⦄ := by
  rw [ExceptT.bind_throw]
  exact RefSpec.throw_ExceptT ec ea

end

/-! ## Exceptions, for `Except` -/

section
variable {εc εa CV AV : Type}
  {γ : Concretization Prop Prop}

@[distill low] theorem RefSpec.throw_Except {Q : CV → AV → Prop} {E : εc → εa → Prop} (ec : εc) (ea : εa) :
    ⦃E ec ea⦄ (MonadExceptOf.throw ec : Except εc CV) ⪯[γ]
      (throw ea : Except εa AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  simp only [throw, throwThe, MonadicWP.wp_throw_Except_apply_eq, EPostsConcretization.ePosts_fun]
  exact le_iSup_of_le ea PartialOrder.rel_refl

@[distill 90] theorem RefSpec.throw_throw_bind_Except {AV₁ : Type} {Q : CV → AV → Prop} {E : εc → εa → Prop}
    (ec : εc) (ea : εa) (k : AV₁ → Except εa AV) :
    ⦃E ec ea⦄ (MonadExceptOf.throw ec : Except εc CV) ⪯[γ] (throw ea >>= k) ⦃Q; E⦄ :=
  RefSpec.throw_Except ec ea

@[distill high] theorem RefSpec.throw_bind_Except {CV₂ : Type} {Q : CV₂ → AV → Prop} {E : εc → εa → Prop}
    (ec : εc) (k : CV → Except εc CV₂) (a : Except εa AV) :
    ⦃wrp γ (MonadExceptOf.throw ec : Except εc CV₂) a Q E⦄
      (throw ec >>= k) ⪯[γ] a ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_refl⟩

@[distill 950] theorem RefSpec.tryCatch_Except {Q : CV → AV → Prop} {E : εc → εa → Prop}
    {cx : Except εc CV} {ax : Except εa AV}
    {ch : εc → Except εc CV} {ah : εa → Except εa AV} :
    ⦃wrp γ cx ax Q (fun ec ea => wrp γ (ch ec) (ah ea) Q E)⦄
      (MonadExceptOf.tryCatch cx ch) ⪯[γ] (MonadExceptOf.tryCatch ax ah) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  simp only [MonadicWP.wp_tryCatch_Except_apply_eq]
  refine PartialOrder.rel_trans (wrp_transport (P := wrp γ cx ax Q fun ec ea =>
    wrp γ (ch ec) (ah ea) Q E) PartialOrder.rel_refl Qa fun ea => wp (ah ea) Qa Ea) ?_
  refine WP.wp_mono (x := cx) PartialOrder.rel_refl ?_
  intro ec
  show iSup (fun ea => wrp γ (ch ec) (ah ea) Q E ⊓ γ.pred (wp (ah ea) Qa Ea)) ⊑ _
  exact iSup_le _ _ fun ea => wrp_transport PartialOrder.rel_refl Qa Ea

end

end Distillery
