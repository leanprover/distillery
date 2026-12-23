module

/-!
# Pure refinement

`PureRefinement cv av P Q` is the refinement triple of a pure concrete value `cv` and a pure
abstract value `av`: under the precondition `P`, the values are related by `Q`. The
`@[distill_pure]` rules derive it by recursion over `cv`, and each bind of a concrete value `c` to
an abstract value `x` contributes the hypothesis `PureRefinement c x True Q`.
-/

public section

namespace Distillery

/-- The relation `f a = b` of the function `f`. -/
def FunRel (f : α → β) : α → β → Prop := fun a b => f a = b

@[simp] theorem funRel_iff {f : α → β} {a : α} {b : β} : FunRel f a b ↔ f a = b := Iff.rfl

/-- Under the precondition `P`, the concrete value `cv` and the abstract value `av` are related
by `Q`. -/
@[expose] def PureRefinement {CV : Type u} {AV : Type v} (cv : CV) (av : AV) (P : Prop) (Q : CV → AV → Prop) :
    Prop :=
  P → Q cv av

section PureRefinement
variable {CV : Type u} {AV : Type v} {cv : CV} {av : AV} {P P' : Prop} {Q : CV → AV → Prop}

theorem PureRefinement.rel (h : PureRefinement cv av True Q) : Q cv av := h trivial

theorem PureRefinement.of_rel (h : Q cv av) : PureRefinement cv av True Q := fun _ => h

@[simp, grind norm] theorem PureRefinement.true_eq : PureRefinement cv av True Q = Q cv av :=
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

theorem PureRefinement.map {CV : Type u} {AV : Type v} {C : Type u'} {A : Type v'} {cv : CV}
    {av : AV} {P : Prop} {R : CV → AV → Prop} {c : C} {a : A} {Q : C → A → Prop}
    (h₁ : PureRefinement cv av P R) (h : R cv av → Q c a) : PureRefinement c a P Q :=
  fun hp => h (h₁ hp)

theorem PureRefinement.bind {CV : Type u} {AV : Type v} {C : Type u'} {A : Type v'} {cv : CV}
    {av : AV} {P P' : Prop} {R : CV → AV → Prop} {c : C} {a : A} {Q : C → A → Prop}
    (h₁ : PureRefinement cv av P R) (h : R cv av → PureRefinement c a P' Q) :
    PureRefinement c a (P ∧ P') Q :=
  fun ⟨hp, hp'⟩ => h (h₁ hp) hp'

end Congr

end Distillery
