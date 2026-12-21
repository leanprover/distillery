/-!
# Pure refinement

`PureRefinement cv av P Q` is the refinement triple of a pure concrete value `cv` and a pure
abstract value `av`: under the precondition `P`, the values are related by `Q`. The
`@[distill_pure]` rules derive it by recursion over `cv`, and each bind of a concrete value `c` to
an abstract value `x` contributes the hypothesis `PureRefinement c x True Q`.
-/

namespace Distillery

/-- The relation `f a = b` of the function `f`. -/
def FunRel (f : α → β) : α → β → Prop := fun a b => f a = b

@[simp] theorem funRel_iff {f : α → β} {a : α} {b : β} : FunRel f a b ↔ f a = b := Iff.rfl

/-- Under the precondition `P`, the concrete value `cv` and the abstract value `av` are related
by `Q`. -/
def PureRefinement {CV : Type u} {AV : Type v} (cv : CV) (av : AV) (P : Prop) (Q : CV → AV → Prop) :
    Prop :=
  P → Q cv av

section PureRefinement
variable {CV : Type u} {AV : Type v} {cv : CV} {av : AV} {P P' : Prop} {Q : CV → AV → Prop}

theorem pureRefinement_iff : PureRefinement cv av P Q ↔ (P → Q cv av) := Iff.rfl

theorem PureRefinement.rel (h : PureRefinement cv av True Q) : Q cv av := h trivial

theorem PureRefinement.of_rel (h : Q cv av) : PureRefinement cv av True Q := fun _ => h

@[grind norm] theorem PureRefinement.true_eq : PureRefinement cv av True Q = Q cv av :=
  propext ⟨PureRefinement.rel, PureRefinement.of_rel⟩

theorem PureRefinement.of_pre_eq (h : PureRefinement cv av P Q) (e : P = P') :
    PureRefinement cv av P' Q :=
  e ▸ h

theorem PureRefinement.weaken_pre (h : PureRefinement cv av P Q) (hpre : P' → P) :
    PureRefinement cv av P' Q :=
  fun h' => h (hpre h')

theorem PureRefinement.of_val_eq {av' : AV} (h : PureRefinement cv av P Q) (e : av = av') :
    PureRefinement cv av' P Q :=
  e ▸ h

theorem PureRefinement.of_cv_eq {cv' : CV} (h : PureRefinement cv' av P Q) (e : cv = cv') :
    PureRefinement cv av P Q :=
  e ▸ h

theorem PureRefinement.punit : PureRefinement (PUnit.unit : PUnit.{u + 1}) PUnit.unit True Eq :=
  PureRefinement.of_rel rfl

theorem PureRefinement.trivial : PureRefinement cv av True fun _ _ => True :=
  fun _ => True.intro

theorem PureRefinement.funRel {f : CV → AV} : PureRefinement cv (f cv) True (FunRel f) :=
  PureRefinement.of_rel rfl

end PureRefinement

section Congr
variable {α₁ : Type u₁} {α₂ : Type u₂} {α₃ : Type u₃} {β : Type v}
  {a₁ x₁ : α₁} {a₂ x₂ : α₂} {a₃ x₃ : α₃} {P₁ P₂ P₃ : Prop}
  {R₁ : α₁ → α₁ → Prop} {R₂ : α₂ → α₂ → Prop} {R₃ : α₃ → α₃ → Prop} {R : β → β → Prop}

theorem PureRefinement.congr₁_of (f : α₁ → β) (h : ∀ a₁ x₁, R₁ a₁ x₁ → R (f a₁) (f x₁))
    (h₁ : PureRefinement a₁ x₁ P₁ R₁) : PureRefinement (f a₁) (f x₁) P₁ R :=
  fun hp₁ => h _ _ (h₁ hp₁)

theorem PureRefinement.congr₂_of (f : α₁ → α₂ → β)
    (h : ∀ a₁ x₁ a₂ x₂, R₁ a₁ x₁ → R₂ a₂ x₂ → R (f a₁ a₂) (f x₁ x₂))
    (h₁ : PureRefinement a₁ x₁ P₁ R₁) (h₂ : PureRefinement a₂ x₂ P₂ R₂) :
    PureRefinement (f a₁ a₂) (f x₁ x₂) (P₁ ∧ P₂) R :=
  fun ⟨hp₁, hp₂⟩ => h _ _ _ _ (h₁ hp₁) (h₂ hp₂)

theorem PureRefinement.congr₃_of (f : α₁ → α₂ → α₃ → β)
    (h : ∀ a₁ x₁ a₂ x₂ a₃ x₃, R₁ a₁ x₁ → R₂ a₂ x₂ → R₃ a₃ x₃ → R (f a₁ a₂ a₃) (f x₁ x₂ x₃))
    (h₁ : PureRefinement a₁ x₁ P₁ R₁) (h₂ : PureRefinement a₂ x₂ P₂ R₂)
    (h₃ : PureRefinement a₃ x₃ P₃ R₃) :
    PureRefinement (f a₁ a₂ a₃) (f x₁ x₂ x₃) (P₁ ∧ P₂ ∧ P₃) R :=
  fun ⟨hp₁, hp₂, hp₃⟩ => h _ _ _ _ _ _ (h₁ hp₁) (h₂ hp₂) (h₃ hp₃)

theorem PureRefinement.congr₁ (f : α₁ → β) (h₁ : PureRefinement a₁ x₁ P₁ Eq) :
    PureRefinement (f a₁) (f x₁) P₁ Eq :=
  PureRefinement.congr₁_of (R₁ := Eq) (R := Eq) f (fun _ _ => congrArg f) h₁

theorem PureRefinement.congr₂ (f : α₁ → α₂ → β) (h₁ : PureRefinement a₁ x₁ P₁ Eq)
    (h₂ : PureRefinement a₂ x₂ P₂ Eq) : PureRefinement (f a₁ a₂) (f x₁ x₂) (P₁ ∧ P₂) Eq :=
  PureRefinement.congr₂_of (R₁ := Eq) (R₂ := Eq) (R := Eq) f
    (fun _ _ _ _ e₁ e₂ => e₁ ▸ e₂ ▸ rfl) h₁ h₂

theorem PureRefinement.congr₃ (f : α₁ → α₂ → α₃ → β) (h₁ : PureRefinement a₁ x₁ P₁ Eq)
    (h₂ : PureRefinement a₂ x₂ P₂ Eq) (h₃ : PureRefinement a₃ x₃ P₃ Eq) :
    PureRefinement (f a₁ a₂ a₃) (f x₁ x₂ x₃) (P₁ ∧ P₂ ∧ P₃) Eq :=
  PureRefinement.congr₃_of (R₁ := Eq) (R₂ := Eq) (R₃ := Eq) (R := Eq) f
    (fun _ _ _ _ _ _ e₁ e₂ e₃ => e₁ ▸ e₂ ▸ e₃ ▸ rfl) h₁ h₂ h₃

end Congr

end Distillery
