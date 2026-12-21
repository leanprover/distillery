import Distillery.Concretization

/-!
# Concretization of exception postconditions

The return relation `Q : CVal → AVal → CPred` relates the values that a concrete and an abstract
program return. The exception relation `E : ERels` relates the values that they throw. `ERels`
mirrors the concrete exception stack, one component per concrete layer:

| `CEPosts` | `AEPosts` | `ERels` |
|---|---|---|
| `EStack⟨⟩` | `EStack⟨⟩` | `EStack⟨⟩` |
| `εc → CPred` | `εa → APred` | `εc → εa → CPred` |
| `εc → CPred` | `EStack⟨⟩` | `εc → AVal → CPred` |
| `(εc → CPred) × C` | `(εa → APred) × A` | `(εc → εa → CPred) × ERels'` |
| `(εc → CPred) × C` | `A` | `(εc → AVal → CPred) × ERels'` |

A layer that both programs have carries a relation `R`, and `R ec ea` states that the concrete
thrown value `ec` corresponds to the abstract thrown value `ea`. A layer that only the concrete
program has is an exit layer: its relation `X ec av` states that the concrete thrown value `ec`
corresponds to the abstract return value `av`. Layers align from the outside in.

`EPostsConcretization.ePosts γ E Qa Ea` is the concrete exception postcondition for the abstract
postcondition `Qa` and the abstract exception postconditions `Ea`. On an aligned layer it is
`γ.post R Ea`, and on an exit layer it is `γ.post X Qa`, as `γ.post Q Qa` is on returned values.
Example: under `Concretization.dropState`, the exit relation `fun l av o => l = ra ∧ o = av` gives
the postcondition `fun l o => l = ra ∧ Qa o`: the program exits at `ra`, and its final state
satisfies the abstract postcondition.

`EPostsConcretization.PostFree E` states that `ePosts γ E` ignores `Qa` and the abstract value
type. The empty stack and the aligned layers satisfy it for every `E`, and an exit layer for the
relation `⊥` at the exit layer, at one abstract value type. `RefSpec.bind` needs it, and
`RefSpec.bind_exit` binds over an exit layer with any relation.

An `ExceptT` below a `ReaderT` or a `StateT` has the predicates of its own depth. In
`ExceptT String (ReaderT String (ExceptT Nat (StateT Nat Demonic)))`, the outer layer is
`String → (String → Nat → Prop)` and the inner one `Nat → (Nat → Prop)`. The layers of a product
stack therefore take any predicate types `P` and `P'`, and an aligned layer concretizes by
`LayerConcretization.layer γ : Concretization P P'`: `γ` itself at the depth of `γ`, and the
identity on a predicate type that both programs share. An exit layer has the predicates `CPred`
of the programs, since `γ.post X Qa` has the type `εc → CPred`.
-/

open Std.WP Lean.Order

namespace Distillery

universe u v v' v₁ v₂ v₃ w w₁ w₂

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

/-- The concrete exception postconditions of the exception relation `E` are the same for the
abstract value types `AVal` and `AVal'`, and for all abstract postconditions. -/
class EPostsConcretization.PostFree (CPred APred : Type w) (AVal : Type v) (AVal' : Type v')
    (CEPosts : Type w₁) (AEPosts : Type w₂) {ERels : Type u} [CompleteLattice CPred]
    [CompleteLattice APred] [CompleteLattice CEPosts] [CompleteLattice ERels]
    [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred AVal' CEPosts AEPosts ERels] (E : ERels) : Prop where
  ePosts_eq (γ : Concretization CPred APred) (Qa : AVal → APred) (Qa' : AVal' → APred)
    (Ea : AEPosts) :
    EPostsConcretization.ePosts (AVal := AVal) (CEPosts := CEPosts) γ E Qa Ea =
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

instance {AVal : Type v} {AVal' : Type v'} {E : EStack⟨⟩} :
    EPostsConcretization.PostFree CPred APred AVal AVal' EStack⟨⟩ EStack⟨⟩ E where
  ePosts_eq _ _ _ _ := rfl

noncomputable instance {εc εa : Type u} {AVal : Type v} :
    EPostsConcretization CPred APred AVal (εc → CPred) (εa → APred) (εc → εa → CPred) where
  ePosts γ R _ Ea := γ.post R Ea
  ePosts_mono γ _ _ _ Ea h := γ.post_mono Ea h
  ePosts_mono_post _ _ _ _ _ _ := PartialOrder.rel_refl

instance {AVal : Type v} {AVal' : Type v'} {εc εa : Type u} {E : εc → εa → CPred} :
    EPostsConcretization.PostFree CPred APred AVal AVal' (εc → CPred) (εa → APred) E where
  ePosts_eq _ _ _ _ := rfl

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

instance {AVal : Type v} {AVal' : Type v'} {εc εa : Type u} {P P' : Type w₁} {C : Type v₁}
    {A : Type v₂} {ERels : Type v₃} [CompleteLattice P] [CompleteLattice P']
    [LayerConcretization CPred APred P P']
    [CompleteLattice C] [CompleteLattice ERels] [EPostsConcretization CPred APred AVal C A ERels]
    [EPostsConcretization CPred APred AVal' C A ERels] {E : (εc → εa → P) × ERels}
    [EPostsConcretization.PostFree CPred APred AVal AVal' C A E.2] :
    EPostsConcretization.PostFree CPred APred AVal AVal' ((εc → P) × C) ((εa → P') × A) E where
  ePosts_eq γ Qa Qa' Ea := by
    show (_, _) = (_, _)
    rw [EPostsConcretization.PostFree.ePosts_eq (AVal' := AVal') (E := E.2) γ Qa Qa' Ea.2]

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

instance {AVal : Type v} {εc : Type u} :
    EPostsConcretization.PostFree CPred APred AVal AVal (εc → CPred) EStack⟨⟩
      (⊥ : εc → AVal → CPred) where
  ePosts_eq γ _ _ _ := by
    show γ.post ⊥ _ = γ.post ⊥ _
    rw [Concretization.post_bot, Concretization.post_bot]

instance {AVal : Type v} {εc : Type u} {C : Type v₁} {A : Type v₂} {ERels : Type v₃}
    [CompleteLattice C] [CompleteLattice ERels] [EPostsConcretization CPred APred AVal C A ERels]
    {E : ERels} [EPostsConcretization.PostFree CPred APred AVal AVal C A E] :
    EPostsConcretization.PostFree CPred APred AVal AVal ((εc → CPred) × C) A
      ((⊥, E) : (εc → AVal → CPred) × ERels) where
  ePosts_eq γ Qa Qa' Ea := by
    show (γ.post ⊥ Qa, _) = (γ.post ⊥ Qa', _)
    rw [Concretization.post_bot, Concretization.post_bot,
      EPostsConcretization.PostFree.ePosts_eq (AVal' := AVal) (E := E) γ Qa Qa' Ea]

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

@[simp, grind norm] theorem ePosts_cons_layer {AVal : Type v} {εc εa : Type u} {P P' : Type w₁}
    {C : Type v₁} {A : Type v₂} {ERels : Type v₃} [CompleteLattice P] [CompleteLattice P']
    [LayerConcretization CPred APred P P']
    [CompleteLattice C] [CompleteLattice ERels] [EPostsConcretization CPred APred AVal C A ERels]
    (γ : Concretization CPred APred) (E : (εc → εa → P) × ERels) (Qa : AVal → APred)
    (Ea : (εa → P') × A) :
    ePosts (CEPosts := (εc → P) × C) γ E Qa Ea =
      ((LayerConcretization.layer γ).post E.1 Ea.1, ePosts γ E.2 Qa Ea.2) := rfl

@[simp, grind norm] theorem layer_self (γ : Concretization CPred APred) :
    LayerConcretization.layer (P := CPred) (P' := APred) γ = γ := rfl

@[simp, grind norm] theorem layer_id {P : Type w₁} [CompleteLattice P]
    (γ : Concretization CPred APred) :
    LayerConcretization.layer (P := P) (P' := P) γ = Concretization.id := rfl

@[simp, grind norm] theorem ePosts_cons_exit {AVal : Type v} {εc : Type u} {C : Type v₁}
    {A : Type v₂} {ERels : Type v₃} [CompleteLattice C] [CompleteLattice ERels]
    [EPostsConcretization CPred APred AVal C A ERels] (γ : Concretization CPred APred)
    (E : (εc → AVal → CPred) × ERels) (Qa : AVal → APred) (Ea : A) :
    ePosts (CEPosts := (εc → CPred) × C) γ E Qa Ea = (γ.post E.1 Qa, ePosts γ E.2 Qa Ea) := rfl

end EPostsConcretization

end Distillery
