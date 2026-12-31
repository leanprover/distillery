module

/-!
# Pure refinement

`PureRefinement cv av P Q` is the refinement triple of a pure concrete value `cv` and a pure
abstract value `av`: under the precondition `P`, the values are related by `Q`. The
`@[distill_pure]` rules derive it by recursion over `cv`, and each bind of a concrete value `c` to
an abstract value `x` contributes the hypothesis `PureRefinement c x True Q`.

A relation `(f · = ·)` of a function `f` reduces to `Eq` at the value `f cv`. `PureRefinement.comp_eq`
rewrites the hypotheses of a run to this form: `PureRefinement s x True (S.x · = ·)` becomes
`PureRefinement s.x x True Eq`, so the read `s.x` abstracts to `x`. `PureRefinement.of_comp_eq` is the rule
of the lowest priority for a goal under such a relation. If the relation of a goal is open, a rule for a
specific `f` must select it, such as `PureRefinement c c.toNat True (UInt64.toNat · = ·)` for a word `c`.

The relation of two pairs is `Eq` or a `ProdRel R S`, which relates the components. For a pair of a
`BitVec 64` and a `Nat` with the abstract values `n : Nat` and `m : Nat`, `R` is `(·.toNat = ·)` and
`S` is `Eq`. The rule `PureRefinement.prod_mk` derives `ProdRel R S`, and
`attribute [local distill_pure] PureRefinement.prod_mk` selects it for the pairs of a file.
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

theorem PureRefinement.trivial : PureRefinement cv av True fun _ _ => True :=
  fun _ => True.intro

theorem PureRefinement.trans_eq {t : AV} (h : PureRefinement cv t P Q)
    (h' : PureRefinement t av P' Eq) : PureRefinement cv av (P ∧ P') Q :=
  fun ⟨hp, hp'⟩ => h' hp' ▸ h hp

theorem PureRefinement.of_fun {f : CV → AV} : PureRefinement cv (f cv) True (f · = ·) :=
  PureRefinement.of_rel rfl

theorem PureRefinement.of_comp_eq {f : CV → AV} (h : PureRefinement (f cv) av P Eq) :
    PureRefinement cv av P (f · = ·) := h

theorem PureRefinement.comp_eq {f : CV → AV} :
    PureRefinement cv av P (f · = ·) = PureRefinement (f cv) av P Eq := rfl

theorem PureRefinement.refl {c : CV} : PureRefinement c c True Eq :=
  PureRefinement.of_rel rfl

theorem PureRefinement.punit {c : PUnit} : PureRefinement c PUnit.unit True Eq :=
  PureRefinement.refl

theorem PureRefinement.forInStep {C : Type u'} {A : Type v'} {c : ForInStep C} {a : ForInStep A} :
    PureRefinement c a True fun _ _ => True :=
  PureRefinement.of_rel True.intro

theorem PureRefinement.of_forall {C : Type u'} {A : Type v'} (h : ∀ R, PureRefinement cv av True R)
    (f : CV → C) (g : AV → A) (R : C → A → Prop) : PureRefinement (f cv) (g av) True R :=
  h fun c a => R (f c) (g a)

/-- The relation of the pairs `c` and `x` whose first components are related by `R` and whose second
components are related by `S`. -/
@[expose] def ProdRel {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} (R : α → α' → Prop)
    (S : β → β' → Prop) (c : α × β) (x : α' × β') : Prop :=
  R c.1 x.1 ∧ S c.2 x.2

@[simp, grind =] theorem ProdRel_iff {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {R : α → α' → Prop} {S : β → β' → Prop} {c : α × β} {x : α' × β'} :
    ProdRel R S c x ↔ R c.1 x.1 ∧ S c.2 x.2 := Iff.rfl

theorem PureRefinement.prod_rel {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {R : α → α' → Prop} {S : β → β' → Prop} {c : α × β} {x : α' × β'}
    (h : PureRefinement c x True (ProdRel R S)) :
    PureRefinement c.1 x.1 True R ∧ PureRefinement c.2 x.2 True S :=
  ⟨.of_rel h.rel.1, .of_rel h.rel.2⟩

theorem PureRefinement.prod_eq {α : Type u} {β : Type v} {c x : α × β}
    (h : PureRefinement c x True Eq) :
    PureRefinement c.1 x.1 True Eq ∧ PureRefinement c.2 x.2 True Eq :=
  PureRefinement.prod_rel (.of_rel (Prod.ext_iff.mp h.rel))

theorem PureRefinement.prod_mk {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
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
