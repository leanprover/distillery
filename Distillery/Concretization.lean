module

public import Distillery.Order

/-!
# Concretization

A `Concretization CPred APred` is a monotone map `pred : APred → CPred` from abstract assertions
to concrete assertions.

Example. `ofStateRepr st` for `st : Nat × Nat → Nat` has `pred P cs = P (st cs)`. For
`st cs = cs.1 + cs.2`, the abstract assertion `fun as => as < 10` becomes the concrete assertion
`fun cs => cs.1 + cs.2 < 10`.

`γ.withInv I` restricts `γ` to the concrete states that satisfy the invariant `I`. For
`I cs = (cs.2 = 0)`, the assertion `fun as => as < 10` becomes
`fun cs => cs.2 = 0 ∧ cs.1 + cs.2 < 10` under `(ofStateRepr st).withInv I`. A refinement under
`γ.withInv I` assumes `I` in the initial state and establishes `I` in every final state.
-/

public section

open Std.WP Lean.Order

attribute [grind norm] meet_apply meet_prop_eq_and

namespace Distillery

universe u v w

/-- A monotone map from abstract assertions to concrete assertions. -/
structure Concretization (CPred : Type w) (APred : Type w) [CompleteLattice CPred]
    [CompleteLattice APred] where
  /-- The concrete assertion for an abstract assertion. -/
  pred : APred → CPred
  /-- `pred` is monotone. -/
  pred_mono : ∀ {p q : APred}, p ⊑ q → pred p ⊑ pred q

namespace Concretization

variable {CPred APred : Type w} [CompleteLattice CPred] [CompleteLattice APred]

/-- The concrete postcondition for the return relation `Q` and the abstract postcondition `Qa`:
`post Q Qa cv = ⨆ av, Q cv av ⊓ pred (Qa av)`. -/
@[expose] noncomputable def post (r : Concretization CPred APred) {CVal AVal : Type _}
    (Q : CVal → AVal → CPred) (Qa : AVal → APred) : CVal → CPred :=
  fun cv => iSup fun av => Q cv av ⊓ r.pred (Qa av)

theorem post_mono (r : Concretization CPred APred) {CVal AVal : Type _} {Q Q' : CVal → AVal → CPred}
    (Qa : AVal → APred) (h : Q ⊑ Q') : r.post Q Qa ⊑ r.post Q' Qa := fun cv =>
  iSup_le _ _ fun av => PartialOrder.rel_trans (meet_mono_left (h cv av))
    (le_iSup (fun av' => Q' cv av' ⊓ r.pred (Qa av')) av)

theorem post_mono_post (r : Concretization CPred APred) {CVal AVal : Type _}
    (Q : CVal → AVal → CPred) {Qa Qa' : AVal → APred} (h : Qa ⊑ Qa') :
    r.post Q Qa ⊑ r.post Q Qa' := fun cv =>
  iSup_le _ _ fun av => PartialOrder.rel_trans (meet_mono_right (r.pred_mono (h av)))
    (le_iSup (fun av' => Q cv av' ⊓ r.pred (Qa' av')) av)

@[simp] theorem post_eq (r : Concretization CPred APred) {CVal AVal : Type _}
    (f : CVal → AVal) (Qa : AVal → APred) :
    r.post (fun cv av => (⌜f cv = av⌝ : CPred)) Qa = fun cv => r.pred (Qa (f cv)) := by
  funext cv
  refine PartialOrder.rel_antisymm (iSup_le _ _ fun av => ?_) ?_
  · exact CompleteLattice.ofProp_meet_le (by rintro rfl; exact PartialOrder.rel_refl)
  · refine PartialOrder.rel_trans ?_
      (le_iSup (fun av => (⌜f cv = av⌝ : CPred) ⊓ r.pred (Qa av)) (f cv))
    exact le_meet _ _ _ (CompleteLattice.le_ofProp _ _ rfl) PartialOrder.rel_refl

@[simp, grind norm] theorem post_prop {APred : Type} [CompleteLattice APred]
    (r : Concretization Prop APred) {CVal AVal : Type _}
    (Q : CVal → AVal → Prop) (Qa : AVal → APred) (cv : CVal) :
    r.post Q Qa cv = ∃ av, Q cv av ∧ r.pred (Qa av) := by
  simp only [Concretization.post, iSup_prop_eq_exists, meet_prop_eq_and]

@[simp, grind norm] theorem post_pi {σ : Type w} {APred : Type w} [CompleteLattice APred]
    (r : Concretization (σ → Prop) APred) {CVal AVal : Type _}
    (Q : CVal → AVal → σ → Prop) (Qa : AVal → APred) (cv : CVal) (s : σ) :
    r.post Q Qa cv s = ∃ av, Q cv av s ∧ r.pred (Qa av) s := by
  simp only [Concretization.post, iSup_apply, iSup_prop_eq_exists, meet_apply,
    meet_prop_eq_and]

/-- The concretization of a state representation `st : Cσ → Aσ`: `pred P cs = P (st cs)`. -/
@[expose] def ofStateRepr {Cσ Aσ : Type w} {L : Type v} [CompleteLattice L] (st : Cσ → Aσ) :
    Concretization (Cσ → L) (Aσ → L) where
  pred P := fun cs => P (st cs)
  pred_mono h := fun cs => h (st cs)

@[simp, grind norm] theorem ofStateRepr_pred {Cσ Aσ : Type w} {L : Type v} [CompleteLattice L]
    (st : Cσ → Aσ) (P : Aσ → L) : (ofStateRepr st).pred P = fun cs => P (st cs) := rfl

@[simp high] theorem ofStateRepr_pred_bot {Cσ Aσ : Type w} {L : Type v} [CompleteLattice L]
    (st : Cσ → Aσ) : (ofStateRepr st).pred (⊥ : Aσ → L) = ⊥ :=
  funext fun cs => (bot_apply (st cs)).trans (bot_apply cs).symm

instance {Cσ Aσ : Type w} {L : Type v} [CompleteLattice L] (st : Cσ → Aσ) :
    PreservesSup' (ofStateRepr (L := L) st).pred where
  map_sup s := by
    funext cs
    simp only [ofStateRepr_pred, sup_apply]
    congr 1
    funext v
    exact propext ⟨fun ⟨f, hf, hv⟩ => ⟨_, ⟨f, hf, rfl⟩, hv⟩,
      fun ⟨_, ⟨f, hf, he⟩, hv⟩ => ⟨f, hf, by subst he; exact hv⟩⟩

/-- Composition: `(r₁.comp r₂).pred = r₁.pred ∘ r₂.pred`. -/
@[expose] def comp {BPred : Type w} [CompleteLattice BPred] (r₁ : Concretization CPred BPred)
    (r₂ : Concretization BPred APred) : Concretization CPred APred where
  pred := r₁.pred ∘ r₂.pred
  pred_mono h := r₁.pred_mono (r₂.pred_mono h)

theorem ofStateRepr_post_post {Cσ Bσ Aσ : Type} {CVal BVal AVal : Type _} (f : Cσ → Bσ)
    (g : Bσ → Aσ) (Q₁ : CVal → BVal → Cσ → Prop) (Q₂ : BVal → AVal → Bσ → Prop)
    (Qa : AVal → Aσ → Prop) :
    (ofStateRepr f).post Q₁ ((ofStateRepr g).post Q₂ Qa)
      = ((ofStateRepr f).comp (ofStateRepr g)).post
          (fun cv av cs => ∃ bv, Q₁ cv bv cs ∧ Q₂ bv av (f cs)) Qa := by
  funext cv cs
  simp only [post_pi, ofStateRepr_pred]
  apply propext
  constructor
  · rintro ⟨bv, h₁, av, h₂, h⟩
    exact ⟨av, ⟨bv, h₁, h₂⟩, h⟩
  · rintro ⟨av, ⟨bv, h₁, h₂⟩, h⟩
    exact ⟨bv, h₁, av, h₂, h⟩

@[simp, grind norm] theorem comp_pred {BPred : Type w} [CompleteLattice BPred]
    (r₁ : Concretization CPred BPred)
    (r₂ : Concretization BPred APred) (X : APred) : (r₁.comp r₂).pred X = r₁.pred (r₂.pred X) :=
  rfl

instance {BPred : Type w} [CompleteLattice BPred] (r₁ : Concretization CPred BPred)
    (r₂ : Concretization BPred APred) [PreservesSup' r₁.pred] [PreservesSup' r₂.pred] :
    PreservesSup' (r₁.comp r₂).pred where
  map_sup s := by
    show r₁.pred (r₂.pred _) = _
    rw [PreservesSup'.map_sup (f := r₂.pred), PreservesSup'.map_sup (f := r₁.pred)]
    congr 1
    funext y
    refine propext ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- The identity concretization. -/
@[expose] def id {Pred : Type w} [CompleteLattice Pred] : Concretization Pred Pred where
  pred := _root_.id
  pred_mono h := h

@[simp, grind norm] theorem id_pred {Pred : Type w} [CompleteLattice Pred] (X : Pred) :
    (Concretization.id (Pred := Pred)).pred X = X := rfl

instance {Pred : Type w} [CompleteLattice Pred] :
    PreservesSup' (Concretization.id (Pred := Pred)).pred where
  map_sup := PreservesSup.map_sup (f := (_root_.id : Pred → Pred))

/-- The concretization `γ` restricted to the concrete states that satisfy the invariant `I`:
`(γ.withInv I).pred P = I ⊓ γ.pred P`. After `open scoped Distillery.WithInv`, `distill` applies the
specs of `γ` under `γ.withInv I`. -/
@[expose] noncomputable def withInv (γ : Concretization CPred APred) (I : CPred) :
    Concretization CPred APred where
  pred P := I ⊓ γ.pred P
  pred_mono h := meet_mono_right (γ.pred_mono h)

@[simp, grind norm] theorem withInv_pred (γ : Concretization CPred APred) (I : CPred) (P : APred) :
    (γ.withInv I).pred P = I ⊓ γ.pred P := rfl

theorem withInv_post (γ : Concretization CPred APred) (I : CPred) {CVal AVal : Type _}
    (Q : CVal → AVal → CPred) (Qa : AVal → APred) :
    (γ.withInv I).post Q Qa = γ.post (fun cv av => I ⊓ Q cv av) Qa := by
  funext cv
  simp only [post, withInv_pred]
  congr 1
  funext av
  refine PartialOrder.rel_antisymm ?_ ?_
  · exact le_meet _ _ _
      (le_meet _ _ _ (PartialOrder.rel_trans (meet_le_right _ _) (meet_le_left _ _)) (meet_le_left _ _))
      (PartialOrder.rel_trans (meet_le_right _ _) (meet_le_right _ _))
  · exact le_meet _ _ _ (PartialOrder.rel_trans (meet_le_left _ _) (meet_le_right _ _))
      (le_meet _ _ _ (PartialOrder.rel_trans (meet_le_left _ _) (meet_le_left _ _)) (meet_le_right _ _))

instance [Heyting CPred] (γ : Concretization CPred APred) [PreservesSup' γ.pred] (I : CPred) :
    PreservesSup' (γ.withInv I).pred where
  map_sup s := by
    refine PartialOrder.rel_antisymm ?_ (sup_le _ fun q ⟨x, hx, hq⟩ => ?_)
    · rw [withInv_pred, PreservesSup'.map_sup (f := γ.pred)]
      refine PartialOrder.rel_trans meet_le_comm (meet_le_of_le_himp (sup_le _ fun q ⟨x, hx, hq⟩ => ?_))
      subst hq
      exact le_himp_of_meet_le_left (le_sup _ ⟨x, hx, rfl⟩)
    · subst hq
      exact meet_mono_right (γ.pred_mono (le_sup _ hx))

end Concretization

/-! ## Dropping the state

A program in `StateT σ Id` whose result and final state do not depend on the initial state
refines `pure (v, w) : Id (α × σ)` under `dropState`. The return relation `dropStateRel cv av s` holds
when `av = (cv, s)`: the final state becomes the second component of the abstract result. -/

section DropState

/-- The concretization from `Prop` to `σ → Prop`: `pred φ = fun _ => φ`. -/
@[expose] noncomputable def Concretization.dropState {σ : Type} : Concretization (σ → Prop) Prop where
  pred φ := fun _ => φ
  pred_mono h := fun _ => h

@[simp, grind norm] theorem Concretization.dropState_pred (σ : Type) (φ : Prop) :
    (Concretization.dropState (σ := σ)).pred φ = fun _ => φ := rfl

@[simp high] theorem Concretization.dropState_pred_false (σ : Type) :
    (Concretization.dropState (σ := σ)).pred False = ⊥ :=
  funext fun s => ((bot_apply s).trans bot_prop_eq).symm

instance {σ : Type} : PreservesSup' (Concretization.dropState (σ := σ)).pred where
  map_sup s := by
    funext t
    simp only [Concretization.dropState_pred, sup_apply]
    congr 1
    funext v
    exact propext ⟨fun hv => ⟨_, ⟨v, hv, rfl⟩, rfl⟩, fun ⟨_, ⟨x, hx, he⟩, hv⟩ => by subst he; subst hv; exact hx⟩

end DropState

end Distillery
