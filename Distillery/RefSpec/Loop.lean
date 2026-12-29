module

public import Distillery.FixLoop.Basic
public import Distillery.Refinement.Basic
public import Distillery.PureRefinement.Basic
public import Distillery.Tactic.Distill.Shim

/-!
# Refinement specs of `FixLoop` loops

The specs relate a concrete `FixLoop` loop to an abstract `FixLoop` loop under every concretization
`γ` with `PreservesSup' γ.pred`. The loop values `c` and `a` are coupled by the entry
`PureRefinement c a True Rel`. At the start, the value solver abstracts the initial concrete value
`cinit` to `ainit` and gives the relation `Rel`. Each iteration of the two bodies keeps the
coupling, and both bodies continue or both stop. The post of a body matches on the concrete step
and names the abstract step through `∃`, so `distill` synthesizes the abstract step as a witness.

Example. For `forIn FixLoop.mk 0 fun _ c => if c = n then pure (.done c) else pure (.yield (c + 1))`,
the solver gives `ainit := 0` and `Rel := Eq`. The body runs with the entry
`PureRefinement c a True Eq`, so the condition `c = n` becomes `a = n`.

The specs bind `c` and `a` at the types `Whole βc` and `Whole βa`, so a loop with the variables `i` and
`s` runs with one loop value `c`. Its body starts with `have i := c.1; have s := c.2`, and the
abstract body gets `have i := a.1; have s := a.2`.

* `RefSpec.forIn_fixLoop_lockstep` relates two loops. At the stop, the entry of the final values
  establishes the return relation `Q`. Under `RefSpec.bind`, `Q` is the refinement of the two
  continuations.
* `RefSpec.forIn_fixLoop_earlyReturn` relates two loops of `do` blocks with an early return.
* `RefSpec.forIn_fixLoop_exit_earlyReturn` relates a concrete loop whose body throws at an exit layer
  to an abstract loop that returns early. The exit relation of the goal gives the returned value.

`Refinement.forIn_fixLoop` and `Refinement.forIn_fixLoop_exit` are the laws of fixpoint induction
behind the specs, for a relation `R` of the loop values that the user supplies.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization CPred APred}

theorem Refinement.forIn_fixLoop [Heyting CPred] {βc βa : Type w} [Nonempty βa] [WPCont (AM βa)]
    [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels]
    [PreservesSup' γ.pred]
    (R : βc → βa → CPred) {Q : βc → βa → CPred} {E : ERels}
    [EPostsConcretization.PostFree CPred APred (ForInStep βa) βa CEPosts AEPosts E]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hbody : ∀ bc ba, ⦃R bc ba⦄ (fc () bc) ⪯[γ] (fa () ba) ⦃fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥; E⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] (forIn FixLoop.mk ainit fa) ⦃Q; E⦄ := by
  refine FixLoop.forIn_induct fa
    (fun g => ∀ bc ba, ⦃R bc ba⦄ (forIn FixLoop.mk bc fc) ⪯[γ] (g ba) ⦃Q; E⦄)
    (admissible_pi _ fun bc => admissible_pi_apply _ fun ba =>
      Refinement.admissible _ _ _ _)
    (fun g ih bc ba => ?_) cinit ainit
  rw [FixLoop.forIn_eq, FixLoop.step]
  refine Refinement.bind (hbody bc ba) fun rc ra => ?_
  cases rc <;> cases ra
  · exact Refinement.pure_pure PartialOrder.rel_refl
  · exact ⟨bot_le _⟩
  · exact ⟨bot_le _⟩
  · exact ih _ _

end

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'} {A : Type (max w w')}
  {ERels : Type u} {εc : Type w}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
  [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred A]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization CPred APred}

theorem Refinement.forIn_fixLoop_exit [Heyting CPred] {βc βa : Type w} [Nonempty βa] [WPCont (AM βa)]
    [EPostsConcretization CPred APred βa C A ERels]
    [EPostsConcretization CPred APred (ForInStep βa) C A ERels]
    [PreservesSup' γ.pred]
    (R : βc → βa → CPred) {Q : βc → βa → CPred} {E : (εc → βa → CPred) × ERels}
    [EPostsConcretization.PostFree CPred APred (ForInStep βa) βa C A E.2]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hbody : ∀ bc ba, ⦃R bc ba⦄ (fc () bc) ⪯[γ] (fa () ba) ⦃fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥;
        ((fun ec ra => match ra with
          | .done a => E.1 ec a
          | .yield _ => ⊥), E.2)⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] (forIn FixLoop.mk ainit fa) ⦃Q; E⦄ := by
  refine FixLoop.forIn_induct fa
    (fun g => ∀ bc ba, ⦃R bc ba⦄ (forIn FixLoop.mk bc fc) ⪯[γ] (g ba) ⦃Q; E⦄)
    (admissible_pi _ fun bc => admissible_pi_apply _ fun ba =>
      Refinement.admissible _ _ _ _)
    (fun g ih bc ba => ?_) cinit ainit
  rw [FixLoop.forIn_eq, FixLoop.step]
  refine ⟨PartialOrder.rel_trans (hbody bc ba).le_wrp ?_⟩
  refine PartialOrder.rel_trans ?_ (wrp_bind_of_le
    (E₁ := ((fun ec ra => match ra with
      | .done a => E.1 ec a
      | .yield _ => ⊥ : εc → ForInStep βa → CPred), E.2)) fun Qa Ea => ?_)
  · refine wrp_mono_post fun rc ra => ?_
    cases rc <;> cases ra
    · exact wrp_pure (CM := CM) (AM := AM) (AV := βa) (E := E) _ _
    · exact bot_le _
    · exact bot_le _
    · exact (ih _ _).le_wrp
  · rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
    refine Prod.mk_le _ _ _ (fun ec => iSup_le _ _ fun ra => ?_) ?_
    · cases ra with
      | done a =>
        show E.1 ec a ⊓ γ.pred (wp (Pure.pure a : AM βa) Qa Ea) ⊑ _
        rw [MonadicWP.wp_pure_eq]
        exact le_iSup (fun a' => E.1 ec a' ⊓ γ.pred (Qa a')) a
      | yield a => exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)
    · exact PartialOrder.rel_of_eq (EPostsConcretization.PostFree.ePosts_eq (E := E.2) γ _ Qa Ea)

end

/-! ## The specs -/

namespace RefSpec

section
variable {CM AM : Type w → Type v} {σc APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice APred] [CompleteLattice CEPosts] [CompleteLattice AEPosts]
  [MonadicWP CM (σc → Prop) CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization (σc → Prop) APred}

@[distill] theorem forIn_fixLoop_lockstep {βc βa : Type w} [∀ (α : Type w) [Nonempty α], WPCont (AM α)]
    [∀ α : Type w, EPostsConcretization (σc → Prop) APred α CEPosts AEPosts ERels]
    [PreservesSup' γ.pred] {Rel : βc → βa → Prop} {Q : βc → βa → σc → Prop} {E : ERels}
    [∀ α : Type w,
      EPostsConcretization.PostFree (σc → Prop) APred (ForInStep α) α CEPosts AEPosts E]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : (x : Unit) → (a : βa) → AM (ForInStep βa)}
    (hinit : PureRefinement cinit ainit True Rel)
    (hbody : ∀ (c : Whole βc) (a : Whole βa),
      ⦃fun _ => binderNameHint a (fc ()) (PureRefinement (CV := βc) (AV := βa) c a True Rel)⦄
      (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra _ => match rc with
        | .yield c' => ∃ a' : Whole βa, PureRefinement (AV := βa) c' a' True Rel ∧ ra = .yield a'
        | .done c' => ∃ a' : Whole βa, PureRefinement (AV := βa) c' a' True Rel ∧ ra = .done a'; E⦄)
    (hdone : ∀ (c : Whole βc) (a : Whole βa), (fun _ => PureRefinement (CV := βc) (AV := βa) c a True Rel) ⊑ Q c a) :
    ⦃⊤⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] (forIn FixLoop.mk ainit fa) ⦃Q; E⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  refine ⟨PartialOrder.rel_trans (fun _ _ => hinit) (PartialOrder.rel_trans
    (Refinement.forIn_fixLoop (fun c a _ => PureRefinement c a True Rel) fun c a =>
      ⟨PartialOrder.rel_trans (hbody c a).le_wrp (wrp_mono_post fun rc ra s h => ?_)⟩).le_wrp
    (wrp_mono_post hdone))⟩
  cases rc <;> cases ra <;> obtain ⟨_, h, he⟩ := h <;> cases he <;> exact h

@[distill high] theorem forIn_fixLoop_earlyReturn {βc βa CV AV : Type w}
    [∀ (α : Type w) [Nonempty α], WPCont (AM α)]
    [∀ α : Type w, EPostsConcretization (σc → Prop) APred α CEPosts AEPosts ERels]
    [PreservesSup' γ.pred] {Rel : βc → βa → Prop} {Q : CV → AV → σc → Prop} {E : ERels}
    [∀ α : Type w,
      EPostsConcretization.PostFree (σc → Prop) APred (ForInStep α) α CEPosts AEPosts E]
    [∀ α : Type w, EPostsConcretization.PostFree (σc → Prop) APred α AV CEPosts AEPosts E]
    {cinit : βc} {ainit : βa}
    {fc : Unit → Option CV × βc → CM (ForInStep (Option CV × βc))}
    {kc : Option CV × βc → CM CV}
    {fa : (x : Unit) → (a : βa) → AM (ForInStep (Option AV × βa))} {ka : βa → AM AV}
    (hinit : PureRefinement cinit ainit True Rel)
    (hret : ∀ v c, kc (some v, c) = Pure.pure v)
    (hbody : ∀ (c : Whole βc) (a : Whole βa), ⦃fun _ => PureRefinement (CV := βc) (AV := βa) c a True Rel⦄ (fc () (none, c)) ⪯[γ] (fa () a)
      ⦃fun rc ra s => match rc with
        | .yield (none, c') => ∃ a' : Whole βa, PureRefinement (AV := βa) c' a' True Rel ∧ ra = .yield (none, a')
        | .done (none, c') => ∃ a' : Whole βa, PureRefinement (AV := βa) c' a' True Rel ∧ ra = .done (none, a')
        | .done (some v, _) => ∃ v', Q v v' s ∧ ra = .done (some v', a)
        | .yield (some _, _) => False; E⦄)
    (hk : ∀ (c : Whole βc) (a : Whole βa), ⦃fun _ => PureRefinement (CV := βc) (AV := βa) c a True Rel⦄ (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⊤⦄ (forIn FixLoop.mk (none, cinit) fc >>= kc) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => fa x r.2) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  let ka' : Option AV × βa → AM AV := fun r =>
    Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)
  have hloop := Refinement.forIn_fixLoop (γ := γ) (CM := CM) (AM := AM) (E := E)
    (fun r r' _ => r.1 = none ∧ r'.1 = none ∧ PureRefinement r.2 r'.2 True Rel)
    (Q := fun r r' => wrp γ (kc r) (ka' r') Q E)
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fc := fc) (fa := fun x r => fa x r.2) ?_
  · exact Refinement.bind ⟨PartialOrder.rel_trans (fun _ _ => ⟨rfl, rfl, hinit⟩) hloop.le_wrp⟩
      fun _ _ => ⟨PartialOrder.rel_refl⟩
  · rintro ⟨o, c⟩ ⟨o', a⟩
    refine ⟨fun s ⟨h1, h2, h⟩ => ?_⟩
    cases h1; cases h2
    refine (show (fun _ => PureRefinement c a True Rel) ⊑ _ from
      PartialOrder.rel_trans (hbody c a).le_wrp (wrp_mono_post ?_)) s h
    rintro (⟨_ | v, c'⟩ | ⟨_ | v, c'⟩) ra s h
    · obtain ⟨a', h, rfl⟩ := h
      exact (hk c' a').le_wrp s h
    · obtain ⟨v', h, rfl⟩ := h
      simp only [hret]
      exact wrp_pure (Q := Q) v v' s h
    · obtain ⟨a', h, rfl⟩ := h
      exact ⟨rfl, rfl, h⟩
    · exact h.elim

end

section
variable {CM AM : Type w → Type v} {σc APred : Type w} {C : Type w'} {A : Type (max w w')}
  {ERels : Type u} {εc : Type w}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
  [MonadicWP CM (σc → Prop) ((εc → σc → Prop) × C)] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization (σc → Prop) APred}

@[distill] theorem forIn_fixLoop_exit_earlyReturn {βc βa CV AV : Type w}
    [∀ (α : Type w) [Nonempty α], WPCont (AM α)]
    [∀ α : Type w, EPostsConcretization (σc → Prop) APred α C A ERels]
    [PreservesSup' γ.pred] {Rel : βc → βa → Prop} {Q : CV → AV → σc → Prop}
    {E : (εc → AV → σc → Prop) × ERels}
    [∀ α : Type w, EPostsConcretization.PostFree (σc → Prop) APred (ForInStep α) α C A E.2]
    [∀ α : Type w, EPostsConcretization.PostFree (σc → Prop) APred α AV C A E.2]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    {fa : (x : Unit) → (a : βa) → AM (ForInStep (Option AV × βa))} {ka : βa → AM AV}
    (hinit : PureRefinement cinit ainit True Rel)
    (hbody : ∀ (c : Whole βc) (a : Whole βa),
      ⦃fun _ => binderNameHint a (fc ()) (PureRefinement (CV := βc) (AV := βa) c a True Rel)⦄
      (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra _ => match rc with
        | .yield c' => ∃ a' : Whole βa, PureRefinement (AV := βa) c' a' True Rel ∧ ra = .yield (none, a')
        | .done c' => ∃ a' : Whole βa, PureRefinement (AV := βa) c' a' True Rel ∧ ra = .done (none, a');
       ((fun e ra s => ∃ v, E.1 e v s ∧ ra = .done (some v, a)), E.2)⦄)
    (hk : ∀ (c : Whole βc) (a : Whole βa),
      ⦃fun _ => binderNameHint a kc (PureRefinement (CV := βc) (AV := βa) c a True Rel)⦄
      (kc c) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⊤⦄ (forIn FixLoop.mk cinit fc >>= kc) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => fa x r.2) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  have hloop := Refinement.forIn_fixLoop_exit (γ := γ) (CM := CM) (AM := AM)
    (fun c (r : Option AV × βa) _ => r.1 = none ∧ PureRefinement c r.2 True Rel)
    (Q := fun c r _ => r.1 = none ∧ PureRefinement c r.2 True Rel)
    (E := ((fun e r s => ∃ v, r.1 = some v ∧ E.1 e v s), E.2))
    (cinit := cinit) (ainit := (none, ainit)) (fc := fc) (fa := fun x r => fa x r.2) fun c r => ?_
  · refine ⟨PartialOrder.rel_trans (fun _ _ => ⟨rfl, hinit⟩) (PartialOrder.rel_trans hloop.le_wrp
      (PartialOrder.rel_trans (wrp_mono_post ?_) (wrp_bind_of_le ?_)))⟩
    · rintro c ⟨o, a⟩ s ⟨rfl, h⟩
      exact (hk c a).le_wrp s h
    · intro Qa Ea
      rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
      refine Prod.mk_le _ _ _ (fun e s h => ?_)
        (PartialOrder.rel_of_eq (EPostsConcretization.PostFree.ePosts_eq (E := E.2) γ _ Qa Ea))
      simp only [Concretization.post_pi] at h ⊢
      obtain ⟨⟨_, a⟩, ⟨v, rfl, h⟩, hb⟩ := h
      simp only [MonadicWP.wp_pure_eq] at hb
      exact ⟨v, h, hb⟩
  · refine ⟨PartialOrder.rel_trans (fun s h => (hbody c r.2).le_wrp s h.2)
      (PartialOrder.rel_trans (wrp_mono_post ?_) (wrp_mono_epost ?_))⟩
    · rintro (_ | _) ra s ⟨a', h, rfl⟩ <;> exact ⟨rfl, h⟩
    · refine Prod.mk_le _ _ _ (fun e ra s h => ?_) PartialOrder.rel_refl
      obtain ⟨v, h, rfl⟩ := h
      exact ⟨v, rfl, h⟩

end

end RefSpec

end Distillery
