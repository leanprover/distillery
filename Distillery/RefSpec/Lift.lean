module

public import Distillery.Refinement.Basic
public import Distillery.Tactic.Distill.Shim

/-!
# Specs of lifted operations

An operation of a base monad runs in a monad stack through `MonadLift.monadLift`, once for each
transformer. The module registers the equations by which `vcgen` rewrites an operation to this form,
such as `get = monadLift get`, and specs for each transformer. For the concrete program `get` of
`ExceptT ε (StateT σ CM)`, the equations give `MonadLift.monadLift get`, and a spec of this module
continues at `get` of `StateT σ CM`.

The equations have the priority `low`, so a spec of an operation of the full stack comes first.

The abstract stack determines the spec:

* `RefSpec.monadLift_ExceptT` and `RefSpec.monadLift_OptionT` apply if both programs have the layer.
  The abstract program is the lift of the abstract operation.
* `RefSpec.monadLift_ExceptT_exit` and `RefSpec.monadLift_OptionT_exit` apply to an exit layer, which only
  the concrete program has. The abstract program is the abstract operation.

`RefSpec.monadLift_StateT` and `RefSpec.monadLift_ReaderT` lift an operation through a state or an
environment that both programs have, and continue at the concretization `γ` of `ofStateReprT view γ`. For two
states, `ofStateReprT view₁ (ofStateRepr view₂)` thus gives one abstraction for each state. The two specs
apply to base monads without exceptions.
-/

public section

open Std.WP Lean.Order
open Distillery.Concretization (ofStateReprT ofStateReprT_pred)

namespace Distillery

universe u v w w'

theorem Spec.UnfoldLift.modify {m n : Type u → Type v} {σ : Type u} [MonadLift m n]
    [MonadStateOf σ m] (f : σ → σ) :
    (modify f : n PUnit) = MonadLift.monadLift (modify f : m PUnit) := rfl

attribute [distill low] liftM Std.WP.Spec.UnfoldLift.monadLift_trans
  Std.WP.Spec.UnfoldLift.monadLift_refl MonadState.get MonadState.set getThe
  Std.WP.Spec.UnfoldLift.get Std.WP.Spec.UnfoldLift.set Std.WP.Spec.UnfoldLift.modifyGet
  Spec.UnfoldLift.modify MonadState.modifyGet modifyGetThe MonadReader.read readThe
  Std.WP.Spec.UnfoldLift.read

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u} [Monad CM] [LawfulMonad CM] [Monad AM] [LawfulMonad AM]
  [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred]
  [CompleteLattice CEPosts] [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  {εc εa CV AV : Type w}
  [CompleteLattice ERels] [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred} {Q : CV → AV → CPred} {c : CM CV} {a : AM AV}

@[distill] theorem RefSpec.monadLift_ExceptT {E : (εc → εa → CPred) × ERels} :
    ⦃wrp γ c a Q E.2⦄ (MonadLift.monadLift c : ExceptT εc CM CV) ⪯[γ]
      (liftM a : ExceptT εa AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_monadLift_ExceptT_apply (m := CM) c _ _)
  have ha : wp (liftM a : ExceptT εa AM AV) Qa Ea = wp a Qa Ea.2 := by
    have hrun : (liftM a : ExceptT εa AM AV).run = a >>= fun v => Pure.pure (.ok v) :=
      (bind_pure_comp ..).symm
    rw [ExceptT.wp_apply_eq, hrun, MonadicWP.wp_bind_eq]
    simp only [MonadicWP.wp_pure_eq, pushExcept]
  rw [ha]
  exact wrp_transport PartialOrder.rel_refl Qa Ea.2

omit [LawfulMonad CM] [LawfulMonad AM] in
@[distill] theorem RefSpec.monadLift_OptionT {E : (Unit → Unit → CPred) × ERels} :
    ⦃wrp γ c a Q E.2⦄ (MonadLift.monadLift c : OptionT CM CV) ⪯[γ]
      (liftM a : OptionT AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_monadLift_OptionT_apply (m := CM) c)
  have ha : wp (liftM a : OptionT AM AV) Qa Ea = wp a Qa Ea.2 := by
    have hrun : (liftM a : OptionT AM AV).run = a >>= fun v => Pure.pure (some v) := rfl
    rw [OptionT.wp_apply_eq, hrun, MonadicWP.wp_bind_eq]
    simp only [MonadicWP.wp_pure_eq, pushOption]
  rw [ha]
  exact wrp_transport PartialOrder.rel_refl Qa Ea.2

end

@[distill] theorem RefSpec.monadLift_ExceptT_exit {CM AM : Type w → Type v}
    {CPred APred : Type w} {C A : Type (max w w')} {ERels : Type u} {εc CV AV : Type w}
    [Monad CM] [LawfulMonad CM] [Monad AM]
    [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice C]
    [CompleteLattice A]
    [MonadicWP CM CPred C] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    {γ : Concretization CPred APred} {Q : CV → AV → CPred} {c : CM CV} {a : AM AV}
    {E : (εc → AV → CPred) × ERels} :
    ⦃wrp γ c a Q E.2⦄ (MonadLift.monadLift c : ExceptT εc CM CV) ⪯[γ] (a : AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_monadLift_ExceptT_apply (m := CM) c _ _)
  exact wrp_transport PartialOrder.rel_refl Qa Ea

@[distill] theorem RefSpec.monadLift_OptionT_exit {CM AM : Type w → Type v}
    {CPred APred : Type w} {C A : Type (max w w')} {ERels : Type u} {CV AV : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice C]
    [CompleteLattice A]
    [MonadicWP CM CPred C] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    {γ : Concretization CPred APred} {Q : CV → AV → CPred} {c : CM CV} {a : AM AV}
    {E : (Unit → AV → CPred) × ERels} :
    ⦃wrp γ c a Q E.2⦄ (MonadLift.monadLift c : OptionT CM CV) ⪯[γ] (a : AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_monadLift_OptionT_apply (m := CM) c)
  exact wrp_transport PartialOrder.rel_refl Qa Ea

section
variable {CM AM : Type → Type v} {L M : Type} {σc σa CV AV : Type}
  [Monad CM] [Monad AM] [CompleteLattice L] [Heyting L] [CompleteLattice M]
  [MonadicWP CM L EStack⟨⟩] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM M EStack⟨⟩] [MonadicWP.IsDistrib AM]
  {view : σc → σa} {γ : Concretization L M} {Q : CV → AV → σc → L} {c : CM CV} {a : AM AV}
  {E : EStack⟨⟩}

@[distill] theorem RefSpec.monadLift_StateT :
    ⦃fun s => wrp γ c a (fun cv av => Q cv av s) E⦄ (MonadLift.monadLift c : StateT σc CM CV)
      ⪯[ofStateReprT view γ] (liftM a : StateT σa AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans (fun s => ?_) (MonadicWP.le_wp_monadLift_StateT_apply (m := CM) c _)
  have ha : wp (liftM a : StateT σa AM AV) Qa Ea (view s) = wp a (fun v => Qa v (view s)) Ea := by
    have hrun : (liftM a : StateT σa AM AV).run (view s) = a >>= fun v => Pure.pure (v, view s) := rfl
    rw [StateT.wp_apply_eq, hrun, MonadicWP.wp_bind_eq]
    simp only [MonadicWP.wp_pure_eq]
  simp only [meet_apply, ofStateReprT_pred, ha]
  refine PartialOrder.rel_trans (wrp_transport (c := c) PartialOrder.rel_refl (fun v => Qa v (view s)) Ea)
    (WP.wp_mono_post fun cv => ?_)
  simp only [Concretization.post, iSup_apply, meet_apply, ofStateReprT_pred]
  exact PartialOrder.rel_refl

omit [Monad CM] [Monad AM] [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] in
@[distill] theorem RefSpec.monadLift_ReaderT :
    ⦃fun r => wrp γ c a (fun cv av => Q cv av r) E⦄ (MonadLift.monadLift c : ReaderT σc CM CV)
      ⪯[ofStateReprT view γ] (liftM a : ReaderT σa AM AV) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea r => ?_⟩
  rw [MonadicWP.wp_monadLift_ReaderT_apply_eq]
  have ha : wp (liftM a : ReaderT σa AM AV) Qa Ea (view r) = wp a (fun v => Qa v (view r)) Ea := by
    rw [ReaderT.wp_apply_eq]
    rfl
  simp only [meet_apply, ofStateReprT_pred, ha]
  refine PartialOrder.rel_trans (wrp_transport (c := c) PartialOrder.rel_refl (fun v => Qa v (view r)) Ea)
    (WP.wp_mono_post fun cv => ?_)
  simp only [Concretization.post, iSup_apply, meet_apply, ofStateReprT_pred]
  exact PartialOrder.rel_refl

end

end Distillery
