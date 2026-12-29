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

theorem PureRefinement.of_abs_eq {av' : AV} (h : PureRefinement cv av P Q) (e : av = av') :
    PureRefinement cv av' P Q :=
  e ▸ h

theorem PureRefinement.of_conc_eq {cv' : CV} (h : PureRefinement cv' av P Q) (e : cv = cv') :
    PureRefinement cv av P Q :=
  e ▸ h

theorem PureRefinement.punit : PureRefinement PUnit.unit PUnit.unit True Eq :=
  PureRefinement.of_rel rfl

theorem PureRefinement.trivial : PureRefinement cv av True fun _ _ => True :=
  fun _ => True.intro

theorem PureRefinement.of_fun {f : CV → AV} : PureRefinement cv (f cv) True (f · = ·) :=
  PureRefinement.of_rel rfl

theorem PureRefinement.fst_of_forall {α α' : Type u} {β β' : Type v} {a : α} {b : β} {x : α'} {y : β'}
    (h : ∀ R, PureRefinement (a, b) (x, y) True R) (R : α → α' → Prop) : PureRefinement a x True R :=
  h fun p q => R p.1 q.1

theorem PureRefinement.snd_of_forall {α α' : Type u} {β β' : Type v} {a : α} {b : β} {x : α'} {y : β'}
    (h : ∀ R, PureRefinement (a, b) (x, y) True R) (R : β → β' → Prop) : PureRefinement b y True R :=
  h fun p q => R p.2 q.2

theorem PureRefinement.prod_mk_and {α : Type u} {β : Type v} {a x : α} {b y : β}
    (h : PureRefinement (a, b) (x, y) True Eq) :
    PureRefinement a x True Eq ∧ PureRefinement b y True Eq := by
  simp only [PureRefinement.true_eq, Prod.mk.injEq] at h ⊢
  exact h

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
