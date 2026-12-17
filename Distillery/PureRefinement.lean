import Distillery.Demonic

/-!
# Pure refinement

`PureRefinement cv av P Q` is the refinement triple of a pure concrete value `cv` and a pure
abstract value `av`: under the precondition `P`, the values are related by `Q`. The
`@[distill_pure]` rules derive it by recursion over `cv`, and each bind of a concrete value `c` to
an abstract value `x` contributes the hypothesis `PureRefinement c x True Q`.

`Refinement.pure_rel` lifts `PureRefinement` to programs: the abstract program of `pure cv` is
`do Demonic.assert P; pure av`, and the continuation receives `cv` as a variable `c` together with the
hypothesis `PureRefinement c x True Q`.

`wrp_pure_val` is the `distill` rule of `pure cv` over any pair of monads. Its premise
`PureRefinement cv av P R` chooses the abstract value `av`, its premise `P` is a verification
condition, and the continuation receives `cv` and `av`.
-/

open Std.WP Lean.Order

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

theorem PureRefinement.funRel {f : CV → AV} : PureRefinement cv (f cv) True (FunRel f) :=
  PureRefinement.of_rel rfl

end PureRefinement

theorem Refinement.fail {CM : Type → Type} [Monad CM] [MonadicWP CM Prop EStack⟨⟩]
    [MonadicWP.IsLaxDistrib CM] {CV AV : Type}
    {P : Prop} {Q : CV → AV → Prop} {E : EStack⟨⟩} (c : CM CV) :
    ⦃P⦄ c ⪯[Concretization.id Prop] (Demonic.fail : Demonic AV) ⦃Q; E⦄ :=
  ⟨wrp_intro fun _ _ => PartialOrder.rel_trans (meet_le_right _ _) False.elim⟩

theorem Refinement.pure_rel {CM : Type → Type} [Monad CM] [MonadicWP CM Prop EStack⟨⟩]
    [MonadicWP.IsLaxDistrib CM]
    {CV AV : Type} {cv : CV} {av : AV} {P : Prop} {R : CV → AV → Prop}
    (h : PureRefinement cv av P R) {Q : CV → AV → Prop} {E : EStack⟨⟩} :
    ⦃(∀ c x, c = cv → PureRefinement c x True R → Q c x)⦄ (Pure.pure cv : CM CV)
      ⪯[Concretization.id Prop] (Demonic.assert P >>= fun _ => Pure.pure av) ⦃Q; E⦄ := by
  by_cases hP : P
  · rw [Demonic.assert_bind_of_pos hP]
    exact ⟨PartialOrder.rel_trans (fun hpre => hpre cv av rfl (PureRefinement.of_rel (h hP)))
      (wrp_pure cv av)⟩
  · rw [Demonic.assert_bind_of_neg hP]
    exact Refinement.fail _

section
universe w w' u
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem wrp_pure_val {CV AV : Type w} {cv : CV} {av : AV} {P : Prop} {R : CV → AV → Prop}
    (_h : PureRefinement cv av P R) (_hP : P) {Q : CV → AV → CPred} {E : ERels} :
    Q cv av ⊑ wrp γ (pure cv : CM CV) (pure av : AM AV) Q E :=
  wrp_pure cv av

end

end Distillery
