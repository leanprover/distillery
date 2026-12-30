module

public import Distillery.Concretization

/-!
# Concretization of exception postconditions

A refinement of programs that throw relates the thrown values by an exception relation
`E : ERels`, as the return relation `Q` relates the returned values. `EPostsConcretization`
computes the type `ERels` from the exception stacks of the two programs, one component for each
concrete layer. For `c : ExceptT String (StateT Nat Demonic) Unit` and
`a : ExceptT Bool (StateT Nat Demonic) Unit`, `ERels` is `(String → Bool → Nat → Prop) × EStack⟨⟩`,
and `E.1 ec ea s` relates the thrown values `ec` and `ea` in the concrete state `s`. A layer that
only the concrete program has is an exit layer: its relation relates the thrown value to an
abstract return value.

The instances of this module cover the empty stack, the layers that both programs have, and the
exit layers. For other layers, such as two concrete layers `ε₁` and `ε₂` and one abstract layer
`ε₁ ⊕ ε₂`, declare an instance of `EPostsConcretization`.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u u' v v' v₁ v₂ v₃ v₄ w w₁ w₂

/-- Computes the type `ERels` of exception relations between the exception stacks `CEPosts`
and `AEPosts` of programs whose abstract values have the type `AVal`, and the concrete exception
postconditions for an exception relation. -/
class EPostsConcretization (CPred APred : Type w) (AVal : Type v) (CEPosts : Type w₁)
    (AEPosts : Type w₂) (ERels : outParam (Type u)) [CompleteLattice CPred] [CompleteLattice APred]
    [CompleteLattice CEPosts]
    [CompleteLattice ERels] where
  /-- The concrete exception postconditions for the exception relation `E`, the abstract
  postcondition `Qa` and the abstract exception postconditions `Ea`. -/
  ePosts : Concretization CPred APred → ERels → (AVal → APred) → AEPosts → CEPosts
  /-- The concrete exception postconditions grow with the exception relation. -/
  ePosts_mono (γ : Concretization CPred APred) {E E' : ERels} (Qa : AVal → APred) (Ea : AEPosts) :
    E ⊑ E' → ePosts γ E Qa Ea ⊑ ePosts γ E' Qa Ea
  /-- The concrete exception postconditions grow with the abstract postcondition. -/
  ePosts_mono_post (γ : Concretization CPred APred) (E : ERels) {Qa Qa' : AVal → APred}
    (Ea : AEPosts) : Qa ⊑ Qa' → ePosts γ E Qa Ea ⊑ ePosts γ E Qa' Ea

/-- The exception relation of `c₁` and `a₁` in a refinement of `c₁ >>= c₂` by `a₁ >>= a₂`. The abstract
values of `a₁` and `a₂` have the types `AVal` and `AVal'`, and the exception relation of the goal is `E`.
The exception relation of `c₁` and `a₁` is `opE E`. The exception stacks determine `opE`: a layer of
both programs keeps its relation, and an exit layer gets the relation `⊥`, because an exit of `c₁`
relates to no value of `a₁`. -/
class EPostsConcretization.OnBind (CPred APred : Type w) (AVal : Type v) (AVal' : Type v')
    (CEPosts : Type w₁) (AEPosts : Type w₂) {ERels : Type u} {ERels' : Type u'} [CompleteLattice CPred]
    [CompleteLattice APred] [CompleteLattice CEPosts] [CompleteLattice ERels] [CompleteLattice ERels']
    [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred AVal' CEPosts AEPosts ERels']
    (opE : outParam (ERels' → ERels)) : Prop where
  ePosts_le (γ : Concretization CPred APred) (E : ERels') (Qa : AVal → APred) (Qa' : AVal' → APred)
    (Ea : AEPosts) :
    EPostsConcretization.ePosts (AVal := AVal) (CEPosts := CEPosts) γ (opE E) Qa Ea ⊑
      EPostsConcretization.ePosts (AVal := AVal') (CEPosts := CEPosts) γ E Qa' Ea

/-- The concretization of the exception postconditions of an aligned layer whose predicates have
the types `P` and `P'`, for the concretization `γ` of the programs. -/
class LayerConcretization (CPred APred : Type w) (P P' : Type w₁) [CompleteLattice CPred]
    [CompleteLattice APred]
    [CompleteLattice P] [CompleteLattice P'] where
  layer : Concretization CPred APred → Concretization P P'

instance {CPred APred : Type w} [CompleteLattice CPred] [CompleteLattice APred] :
    LayerConcretization CPred APred CPred APred where
  layer γ := γ

instance (priority := low) {CPred APred : Type w} {P : Type w₁} [CompleteLattice CPred]
    [CompleteLattice APred]
    [CompleteLattice P] : LayerConcretization CPred APred P P where
  layer _ := Concretization.id

namespace EPostsConcretization

/-! The instances bind the abstract value type `AVal` after every binder that does not depend on it.
The instance term at an abstract value type `?v` is then a closed prefix applied to `?v`.

For exception layers that interact, a user declares an own instance of `EPostsConcretization`, for
example for a concrete stack with the layers `ε₁` and `ε₂` and an abstract stack with the one layer
`ε₁ ⊕ ε₂`. -/

variable {CPred APred : Type w} [CompleteLattice CPred] [CompleteLattice APred]

instance {AVal : Type v} : EPostsConcretization CPred APred AVal EStack⟨⟩ EStack⟨⟩ EStack⟨⟩ where
  ePosts _ _ _ _ := estack⟨⟩
  ePosts_mono _ _ _ _ _ _ := PartialOrder.rel_refl
  ePosts_mono_post _ _ _ _ _ _ := PartialOrder.rel_refl

noncomputable instance {εc εa : Type u} {AVal : Type v} :
    EPostsConcretization CPred APred AVal (εc → CPred) (εa → APred) (εc → εa → CPred) where
  ePosts γ R _ Ea := γ.post R Ea
  ePosts_mono γ _ _ _ Ea h := γ.post_mono Ea h
  ePosts_mono_post _ _ _ _ _ _ := PartialOrder.rel_refl

/-- A layer that only the concrete program has returns its exceptions as abstract values: the
relation `E ec av` relates the concrete thrown value `ec` to the abstract value `av`, and the
postcondition of `ec` is the concretization of the abstract postcondition `Qa`. -/
noncomputable instance {εc : Type u} {AVal : Type v} :
    EPostsConcretization CPred APred AVal (εc → CPred) EStack⟨⟩ (εc → AVal → CPred) where
  ePosts γ E Qa _ := γ.post E Qa
  ePosts_mono γ _ _ Qa _ h := γ.post_mono Qa h
  ePosts_mono_post γ E _ _ _ h := γ.post_mono_post E h

noncomputable instance {εc εa : Type u} {P P' : Type w₁} {C : Type v₁}
    {A : Type v₂} {ERels : Type v₃} [CompleteLattice P] [CompleteLattice P']
    [LayerConcretization CPred APred P P']
    [CompleteLattice C] [CompleteLattice ERels] {AVal : Type v}
    [EPostsConcretization CPred APred AVal C A ERels] :
    EPostsConcretization CPred APred AVal ((εc → P) × C) ((εa → P') × A)
      ((εc → εa → P) × ERels) where
  ePosts γ E Qa Ea :=
    ((LayerConcretization.layer γ).post E.1 Ea.1, EPostsConcretization.ePosts γ E.2 Qa Ea.2)
  ePosts_mono γ _ _ Qa Ea h :=
    ⟨(LayerConcretization.layer γ).post_mono Ea.1 h.1,
      EPostsConcretization.ePosts_mono γ Qa Ea.2 h.2⟩
  ePosts_mono_post γ E _ _ Ea h :=
    ⟨PartialOrder.rel_refl, EPostsConcretization.ePosts_mono_post γ E.2 Ea.2 h⟩

/-- The exit layer on top of a stack: a layer that only the concrete program has returns its
exceptions as abstract values, as in the instance for a single layer. -/
noncomputable instance (priority := low) {εc : Type u} {C : Type v₁}
    {A : Type v₂} {ERels : Type v₃} [CompleteLattice C] [CompleteLattice ERels] {AVal : Type v}
    [EPostsConcretization CPred APred AVal C A ERels] :
    EPostsConcretization CPred APred AVal ((εc → CPred) × C) A ((εc → AVal → CPred) × ERels) where
  ePosts γ E Qa Ea := (γ.post E.1 Qa, EPostsConcretization.ePosts γ E.2 Qa Ea)
  ePosts_mono γ _ _ Qa Ea h := ⟨γ.post_mono Qa h.1, EPostsConcretization.ePosts_mono γ Qa Ea h.2⟩
  ePosts_mono_post γ E _ _ Ea h :=
    ⟨γ.post_mono_post E.1 h, EPostsConcretization.ePosts_mono_post γ E.2 Ea h⟩

@[simp, grind norm] theorem ePosts_nil {AVal : Type v} (γ : Concretization CPred APred)
    (E : EStack⟨⟩) (Qa : AVal → APred) (Ea : EStack⟨⟩) :
    ePosts γ E Qa Ea = estack⟨⟩ := rfl

@[simp, grind norm] theorem ePosts_fun {AVal : Type v} {εc εa : Type u}
    (γ : Concretization CPred APred) (R : εc → εa → CPred) (Qa : AVal → APred) (Ea : εa → APred) :
    ePosts γ R Qa Ea = γ.post R Ea := rfl

@[simp, grind norm] theorem ePosts_exit {AVal : Type v} {εc : Type u}
    (γ : Concretization CPred APred) (E : εc → AVal → CPred) (Qa : AVal → APred) (Ea : EStack⟨⟩) :
    ePosts (CEPosts := εc → CPred) γ E Qa Ea = γ.post E Qa := rfl

@[simp, grind norm] theorem ePosts_cons {AVal : Type v} {εc εa : Type u} {C : Type v₁}
    {A : Type v₂} {ERels : Type v₃}
    [CompleteLattice C] [CompleteLattice ERels] [EPostsConcretization CPred APred AVal C A ERels]
    (γ : Concretization CPred APred)
    (E : (εc → εa → CPred) × ERels) (Qa : AVal → APred) (Ea : (εa → APred) × A) :
    ePosts (CEPosts := (εc → CPred) × C) γ E Qa Ea = (γ.post E.1 Ea.1, ePosts γ E.2 Qa Ea.2) := rfl

@[simp, grind norm] theorem ePosts_cons_exit {AVal : Type v} {εc : Type u} {C : Type v₁}
    {A : Type v₂} {ERels : Type v₃} [CompleteLattice C] [CompleteLattice ERels]
    [EPostsConcretization CPred APred AVal C A ERels] (γ : Concretization CPred APred)
    (E : (εc → AVal → CPred) × ERels) (Qa : AVal → APred) (Ea : A) :
    ePosts (CEPosts := (εc → CPred) × C) γ E Qa Ea = (γ.post E.1 Qa, ePosts γ E.2 Qa Ea) := rfl

/-! ## Sequential composition -/

section
variable {AVal : Type v} {AVal' : Type v'} {εc εa : Type u}

instance : OnBind CPred APred AVal AVal' EStack⟨⟩ EStack⟨⟩ (fun E => E) where
  ePosts_le _ _ _ _ _ := PartialOrder.rel_refl

instance : OnBind CPred APred AVal AVal' (εc → CPred) (εa → APred) (fun E => E) where
  ePosts_le _ _ _ _ _ := PartialOrder.rel_refl

private theorem post_bot_le (γ : Concretization CPred APred) (Qa : AVal → APred) (X : εc → CPred) :
    γ.post ⊥ Qa ⊑ X := fun _ => iSup_le _ _ fun _ => by
  simp only [bot_apply]
  exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)

instance : OnBind CPred APred AVal AVal' (εc → CPred) EStack⟨⟩ (fun _ => ⊥) where
  ePosts_le γ _ Qa _ _ := post_bot_le γ Qa _

variable {C : Type v₁} {A : Type v₂} {ERels : Type v₃} {ERels' : Type v₄} [CompleteLattice C]
  [CompleteLattice ERels] [CompleteLattice ERels'] [EPostsConcretization CPred APred AVal C A ERels]
  [EPostsConcretization CPred APred AVal' C A ERels'] {opE : ERels' → ERels}
  [OnBind CPred APred AVal AVal' C A opE]

instance {P P' : Type w₁} [CompleteLattice P] [CompleteLattice P'] [LayerConcretization CPred APred P P'] :
    OnBind CPred APred AVal AVal' ((εc → P) × C) ((εa → P') × A) (fun E => (E.1, opE E.2)) where
  ePosts_le γ E Qa Qa' Ea := ⟨PartialOrder.rel_refl, OnBind.ePosts_le γ E.2 Qa Qa' Ea.2⟩

instance : OnBind CPred APred AVal AVal' ((εc → CPred) × C) A (fun E => (⊥, opE E.2)) where
  ePosts_le γ E Qa Qa' Ea := ⟨post_bot_le γ Qa _, OnBind.ePosts_le γ E.2 Qa Qa' Ea⟩

end

/-! ## Invariants -/

/-- The exception relation `E` under `γ.withInv I` is the exception relation `opE I E` under `γ`. The
exception stacks determine `opE`. For `E : (εc → εa → σ → Prop) × EStack⟨⟩`, the first layer of
`opE I E` is `fun ec ea => I ⊓ E.1 ec ea`. -/
class WithInv (CPred APred : Type w) (AVal : Type v) (CEPosts : Type w₁) (AEPosts : Type w₂)
    {ERels : Type u} [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
    (opE : outParam (CPred → ERels → ERels)) : Prop where
  ePosts_withInv (γ : Concretization CPred APred) (I : CPred) (E : ERels) (Qa : AVal → APred)
    (Ea : AEPosts) :
    ePosts (CEPosts := CEPosts) (γ.withInv I) E Qa Ea = ePosts (CEPosts := CEPosts) γ (opE I E) Qa Ea

instance {AVal : Type v} : WithInv CPred APred AVal EStack⟨⟩ EStack⟨⟩ FrameOp.ignore where
  ePosts_withInv _ _ _ _ _ := rfl

instance {AVal : Type v} {εc εa : Type u} : WithInv CPred APred AVal (εc → CPred) (εa → APred)
    (FrameOp.pointwise (FrameOp.pointwise meet)) where
  ePosts_withInv γ I E _ Ea := γ.withInv_post I E Ea

instance {AVal : Type v} {εc : Type u} : WithInv CPred APred AVal (εc → CPred) EStack⟨⟩
    (FrameOp.pointwise (FrameOp.pointwise meet)) where
  ePosts_withInv γ I E Qa _ := γ.withInv_post I E Qa

section
variable {AVal : Type v} {εc εa : Type u} {C : Type v₁} {A : Type v₂} {ERels : Type v₃}
  [CompleteLattice C] [CompleteLattice ERels] [EPostsConcretization CPred APred AVal C A ERels]
  {opE : CPred → ERels → ERels} [WithInv CPred APred AVal C A opE]

instance : WithInv CPred APred AVal ((εc → CPred) × C) ((εa → APred) × A)
    (FrameOp.prod (FrameOp.pointwise (FrameOp.pointwise meet)) opE) where
  ePosts_withInv γ I E Qa Ea :=
    Prod.ext (γ.withInv_post I E.1 Ea.1) (WithInv.ePosts_withInv γ I E.2 Qa Ea.2)

instance {P : Type w₁} [CompleteLattice P] : WithInv CPred APred AVal ((εc → P) × C) ((εa → P) × A)
    (FrameOp.prod (FrameOp.pointwise (FrameOp.pointwise FrameOp.ignore)) opE) where
  ePosts_withInv γ I E Qa Ea := Prod.ext rfl (WithInv.ePosts_withInv γ I E.2 Qa Ea.2)

instance : WithInv CPred APred AVal ((εc → CPred) × C) A
    (FrameOp.prod (FrameOp.pointwise (FrameOp.pointwise meet)) opE) where
  ePosts_withInv γ I E Qa Ea :=
    Prod.ext (γ.withInv_post I E.1 Qa) (WithInv.ePosts_withInv γ I E.2 Qa Ea)

end

end EPostsConcretization

end Distillery
