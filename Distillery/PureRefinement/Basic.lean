module

/-!
# Pure refinement

`PureRefinement cv av P Q` is the refinement triple of a pure concrete value `cv` and a pure
abstract value `av`: under the precondition `P`, the values are related by `Q`. The
`@[distill_pure]` rules derive it by recursion over `cv`, and each bind of a concrete value `c` to
an abstract value `x` contributes the hypothesis `PureRefinement c x True Q`.

The relation of two pairs is `Eq` or a `ProdRel R S`, which relates the components. For a pair of a
`BitVec 64` and a `Nat` with the abstract values `n : Nat` and `m : Nat`, `R` is `(·.toNat = ·)` and
`S` is `Eq`. The rule `PureRefinement.prod_mk` derives `ProdRel R S`, and
`attribute [local distill_pure] PureRefinement.prod_mk` selects it for the pairs of a file.
-/

public section

namespace Distillery

/-- The type `α`, as the type of a bound variable that `distill` introduces as one variable. The
loop specs bind the value of the loop variables with it: for `∀ c : Whole (Nat × Nat), G c`, the
run continues on `G c`, and the program reads the loop variables as `c.1` and `c.2`. For
`∃ a : Whole (Nat × Nat), G a`, the witness is one hole. -/
@[expose] def Whole (α : Type u) : Type u := α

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

theorem PureRefinement.prod_eq {α : Type u} {β : Type v} {c x : α × β}
    (h : PureRefinement c x True Eq) :
    PureRefinement c.1 x.1 True Eq ∧ PureRefinement c.2 x.2 True Eq := by
  cases h.rel
  exact ⟨.of_rel rfl, .of_rel rfl⟩

/-- The relation of the pairs `c` and `x` whose first components are related by `R` and whose second
components are related by `S`. -/
@[expose] def ProdRel {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} (R : α → α' → Prop)
    (S : β → β' → Prop) (c : α × β) (x : α' × β') : Prop :=
  R c.1 x.1 ∧ S c.2 x.2

@[simp, grind =] theorem ProdRel.mk_iff {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {R : α → α' → Prop} {S : β → β' → Prop} {c : α × β} {x : α' × β'} :
    ProdRel R S c x ↔ R c.1 x.1 ∧ S c.2 x.2 := Iff.rfl

theorem PureRefinement.prod_rel {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {R : α → α' → Prop} {S : β → β' → Prop} {c : α × β} {x : α' × β'}
    (h : PureRefinement c x True (ProdRel R S)) :
    PureRefinement c.1 x.1 True R ∧ PureRefinement c.2 x.2 True S :=
  ⟨.of_rel h.rel.1, .of_rel h.rel.2⟩

theorem PureRefinement.prod_mk {α : Type u} {β : Type v} {α' : Type u} {β' : Type v}
    {R : α → α' → Prop} {S : β → β' → Prop} {a : α} {b : β} {x : α'} {y : β'} {P P' : Prop}
    (h : PureRefinement a x P R) (h' : PureRefinement b y P' S) :
    PureRefinement (a, b) (x, y) (P ∧ P') (ProdRel R S) :=
  fun ⟨hp, hp'⟩ => ⟨h hp, h' hp'⟩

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
