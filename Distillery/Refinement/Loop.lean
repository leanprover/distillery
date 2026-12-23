module

public import Distillery.FixLoop.Basic
public import Distillery.Refinement.Basic
public import Distillery.WPCont

/-!
# Lockstep spec of `FixLoop` loops

`RefSpec.forIn_fixLoop_lockstep` relates a concrete `FixLoop` loop to an abstract `FixLoop` loop
under every concretization `γ` that preserves suprema. The relation `R bc ba` between the concrete
loop value `bc` and the abstract loop value `ba` holds at the start. One iteration of the two
bodies keeps `R`, and both bodies continue or both stop. At the stop, the bodies establish the
return relation `Q`.

The module also has the specs for a concrete loop whose body throws at an exit layer, and for loops
with an early return.

Example. `ofStateRepr f` preserves suprema (`Concretization.ofStateRepr_pred_iSup`), so the spec
holds for it over every pair of monads with a `FixLoop` loop.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

section
variable {CProg : Type _} {AProg : Type v} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [CCPO AProg] [WP AProg AVal APred AEPosts] [WPCont AProg]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem Refinement.admissible [Heyting CPred]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (P : CPred) (c : CProg) (Q : CVal → AVal → CPred) (E : ERels) :
    admissible fun a : AProg => ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ := by
  refine admissible_iff.mpr fun ch hch hall => ?_
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans (meet_mono_right (γ.pred_mono (WPCont.wp_csup hch Qa Ea))) ?_
  refine PartialOrder.rel_trans (meet_mono_right (hγ _ _)) ?_
  refine PartialOrder.rel_trans (meet_iSup_le _ _) ?_
  exact iSup_le _ _ fun a => wrp_transport (hall a.1 a.2).le_wrp Qa Ea

end

namespace RefSpec

variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization CPred APred}

theorem forIn_fixLoop_lockstep [Heyting CPred] {βc βa : Type w} [Nonempty βa] [WPCont (AM βa)]
    [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (R : βc → βa → CPred) {Q : βc → βa → CPred} {E : ERels}
    [EPostsConcretization.PostFree CPred APred (ForInStep βa) βa CEPosts AEPosts E]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hbody : ∀ bc ba, R bc ba ⊑ wrp γ (fc () bc) (fa () ba) (fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥) E) :
    R cinit ainit ⊑ wrp γ (forIn FixLoop.mk cinit fc) (forIn FixLoop.mk ainit fa) Q E := by
  refine (FixLoop.forIn_induct fa
    (fun g => ∀ bc ba, ⦃R bc ba⦄ (forIn FixLoop.mk bc fc) ⪯[γ] (g ba) ⦃Q; E⦄)
    (admissible_pi _ fun bc => admissible_pi_apply _ fun ba =>
      Refinement.admissible hγ _ _ _ _)
    (fun g ih bc ba => ?_) cinit ainit).le_wrp
  rw [FixLoop.forIn_eq, FixLoop.step]
  refine Refinement.bind ⟨hbody bc ba⟩ fun rc ra => ?_
  cases rc <;> cases ra
  · exact Refinement.pure_pure PartialOrder.rel_refl
  · exact ⟨bot_le _⟩
  · exact ⟨bot_le _⟩
  · exact ih _ _

end RefSpec

/-! ## Loops that exit

A concrete exit layer `εc` sits on top of the concrete exception stack, and the abstract program has
no such layer. The body of the concrete loop exits by a throw at the exit layer, and the abstract
body stops the loop at that point: the body exit relation relates the thrown value `ec` to the
abstract step `.done a` by the exit relation `E.1 ec a` of the loop (`RefSpec.forIn_fixLoop_exit`).
`RefSpec.forIn_fixLoop_exit_bind_pure` binds the abstract loop to `fun _ => pure av₂`, and relates an
exit of the body to `.done a` for every `a` by `E.1 ec av₂`. -/

namespace RefSpec

variable {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'} {A : Type (max w w')}
  {ERels : Type u} {εc : Type w}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
  [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred A]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization CPred APred}

theorem forIn_fixLoop_exit [Heyting CPred] {βc βa : Type w} [Nonempty βa] [WPCont (AM βa)]
    [EPostsConcretization CPred APred βa C A ERels]
    [EPostsConcretization CPred APred (ForInStep βa) C A ERels]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (R : βc → βa → CPred) {Q : βc → βa → CPred} {E : (εc → βa → CPred) × ERels}
    [EPostsConcretization.PostFree CPred APred (ForInStep βa) βa C A E.2]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hbody : ∀ bc ba, R bc ba ⊑ wrp γ (fc () bc) (fa () ba) (fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥)
        ((fun ec ra => match ra with
          | .done a => E.1 ec a
          | .yield _ => ⊥), E.2)) :
    R cinit ainit ⊑ wrp γ (forIn FixLoop.mk cinit fc) (forIn FixLoop.mk ainit fa) Q E := by
  refine (FixLoop.forIn_induct fa
    (fun g => ∀ bc ba, ⦃R bc ba⦄ (forIn FixLoop.mk bc fc) ⪯[γ] (g ba) ⦃Q; E⦄)
    (admissible_pi _ fun bc => admissible_pi_apply _ fun ba =>
      Refinement.admissible hγ _ _ _ _)
    (fun g ih bc ba => ?_) cinit ainit).le_wrp
  rw [FixLoop.forIn_eq, FixLoop.step]
  refine ⟨PartialOrder.rel_trans (hbody bc ba) ?_⟩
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

theorem forIn_fixLoop_exit_bind_pure [Heyting CPred] {βc βa CV₂ AV₂ : Type w} [Nonempty βa]
    [WPCont (AM βa)]
    [EPostsConcretization CPred APred βa C A ERels]
    [EPostsConcretization CPred APred (ForInStep βa) C A ERels]
    [EPostsConcretization CPred APred AV₂ C A ERels]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (R : βc → βa → CPred) {kc : βc → CM CV₂} {av₂ : AV₂} {Q : CV₂ → AV₂ → CPred}
    {E : (εc → AV₂ → CPred) × ERels}
    [EPostsConcretization.PostFree CPred APred (ForInStep βa) βa C A E.2]
    [EPostsConcretization.PostFree CPred APred βa AV₂ C A E.2]
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hbody : ∀ bc ba, R bc ba ⊑ wrp γ (fc () bc) (fa () ba) (fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done _ => wrp γ (kc c) (Pure.pure av₂ : AM AV₂) Q E
        | _, _ => ⊥)
        ((fun ec ra => match ra with
          | .done _ => E.1 ec av₂
          | .yield _ => ⊥), E.2)) :
    R cinit ainit ⊑ wrp γ (forIn FixLoop.mk cinit fc >>= kc)
      (forIn FixLoop.mk ainit fa >>= fun _ => (Pure.pure av₂ : AM AV₂)) Q E := by
  refine PartialOrder.rel_trans
    (forIn_fixLoop_exit (E := ((fun ec _ => E.1 ec av₂), E.2)) hγ R fun bc ba =>
      PartialOrder.rel_trans (hbody bc ba) (wrp_mono_epost ?_))
    (wrp_bind_of_le fun Qa Ea => ?_)
  · refine Prod.mk_le _ _ _ (fun ec ra => ?_) PartialOrder.rel_refl
    cases ra <;> exact PartialOrder.rel_refl
  · rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
    refine Prod.mk_le _ _ _ (fun ec => iSup_le _ _ fun _ => ?_) ?_
    · rw [MonadicWP.wp_pure_eq]
      exact le_iSup (fun a' => E.1 ec a' ⊓ γ.pred (Qa a')) av₂
    · exact PartialOrder.rel_of_eq (EPostsConcretization.PostFree.ePosts_eq (E := E.2) γ _ Qa Ea)

end RefSpec

/-! ## Loops with an early return

The loop `forIn FixLoop.mk (none, i) f` of a `do` block with an early return has a pair as its loop
value: the first component is `some v` after `return v`, and the second component is the loop value
`i` of the block. The relation `R c s a` relates the concrete loop value `c` and the concrete state
`s` to the abstract loop value `a`. The posts of the body match on the concrete step and name the
abstract step through `∃`. The relation comes before the equation of the steps, so the abstract
values are known before the abstract step is assigned.

`RefSpec.forIn_fixLoop_earlyReturn` relates two such loops, and
`RefSpec.forIn_fixLoop_exit_earlyReturn` relates a concrete loop whose body throws at an exit layer to
an abstract loop that returns early. The abstract program of both has the form of a `do` block with
`while'` and `return`, so `Spec.forIn_fixLoop_earlyReturn` applies to it. -/

namespace RefSpec

variable {CM AM : Type w → Type v} {σc APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice APred] [CompleteLattice CEPosts] [CompleteLattice AEPosts]
  [MonadicWP CM (σc → Prop) CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization (σc → Prop) APred}

theorem forIn_fixLoop_earlyReturn {βc βa CV AV : Type w} [Nonempty βa]
    [WPCont (AM (Option AV × βa))]
    [EPostsConcretization (σc → Prop) APred AV CEPosts AEPosts ERels]
    [EPostsConcretization (σc → Prop) APred (Option AV × βa) CEPosts AEPosts ERels]
    [EPostsConcretization (σc → Prop) APred (ForInStep (Option AV × βa)) CEPosts AEPosts ERels]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (R : βc → σc → βa → Prop) {Q : CV → AV → σc → Prop} {E : ERels}
    [EPostsConcretization.PostFree (σc → Prop) APred (ForInStep (Option AV × βa)) (Option AV × βa)
      CEPosts AEPosts E]
    [EPostsConcretization.PostFree (σc → Prop) APred (Option AV × βa) AV CEPosts AEPosts E]
    {cinit : βc} (ainit : βa)
    {fc : Unit → Option CV × βc → CM (ForInStep (Option CV × βc))}
    {kc : Option CV × βc → CM CV}
    {fa : βa → AM (ForInStep (Option AV × βa))} {ka : βa → AM AV}
    (hret : ∀ v c, kc (some v, c) = Pure.pure v)
    (hbody : ∀ i i', (fun s => R i s i') ⊑ wrp γ (fc () (none, i)) (fa i') (fun rc ra s => match rc with
        | .yield (none, c') => ∃ a', R c' s a' ∧ ra = .yield (none, a')
        | .done (none, c') => ∃ a', R c' s a' ∧ ra = .done (none, a')
        | .done (some v, _) => ∃ v', Q v v' s ∧ ra = .done (some v', i')
        | .yield (some _, _) => False) E)
    (hk : ∀ i i', (fun s => R i s i') ⊑ wrp γ (kc (none, i)) (ka i') Q E) :
    (fun s => R cinit s ainit) ⊑ wrp γ (forIn FixLoop.mk (none, cinit) fc >>= kc)
      (forIn FixLoop.mk (none, ainit) (fun _ r => fa r.2) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)) Q E := by
  let ka' : Option AV × βa → AM AV := fun r =>
    Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)
  have hloop := forIn_fixLoop_lockstep (γ := γ) (CM := CM) (AM := AM) (E := E) hγ
    (fun r r' s => r.1 = none ∧ r'.1 = none ∧ R r.2 s r'.2) (Q := fun r r' => wrp γ (kc r) (ka' r') Q E)
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fc := fc) (fa := fun _ r => fa r.2) ?_
  · exact PartialOrder.rel_trans (fun s h => ⟨rfl, rfl, h⟩) (PartialOrder.rel_trans hloop
      (Refinement.bind ⟨PartialOrder.rel_refl⟩ fun _ _ => ⟨PartialOrder.rel_refl⟩).le_wrp)
  · rintro ⟨o, c⟩ ⟨o', a⟩ s ⟨rfl, rfl, h⟩
    refine (show (fun s => R c s a) ⊑ _ from
      PartialOrder.rel_trans (hbody c a) (wrp_mono_post ?_)) s h
    rintro (⟨_ | v, c'⟩ | ⟨_ | v, c'⟩) ra s h
    · obtain ⟨a', h, rfl⟩ := h
      exact hk c' a' s h
    · obtain ⟨v', h, rfl⟩ := h
      simp only [hret]
      exact wrp_pure (Q := Q) v v' s h
    · obtain ⟨a', h, rfl⟩ := h
      exact ⟨rfl, rfl, h⟩
    · exact h.elim

end RefSpec

namespace RefSpec

variable {CM AM : Type w → Type v} {σc APred : Type w} {C : Type w'} {A : Type (max w w')}
  {ERels : Type u} {εc : Type w}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
  [MonadicWP CM (σc → Prop) ((εc → σc → Prop) × C)] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization (σc → Prop) APred}

theorem forIn_fixLoop_exit_earlyReturn {βc βa CV AV : Type w} [Nonempty βa]
    [WPCont (AM (Option AV × βa))]
    [EPostsConcretization (σc → Prop) APred AV C A ERels]
    [EPostsConcretization (σc → Prop) APred (Option AV × βa) C A ERels]
    [EPostsConcretization (σc → Prop) APred (ForInStep (Option AV × βa)) C A ERels]
    (hγ : ∀ (ι : Type v) (X : ι → APred), γ.pred (iSup X) ⊑ iSup fun i => γ.pred (X i))
    (R : βc → σc → βa → Prop) {Q : CV → AV → σc → Prop} {E : (εc → AV → σc → Prop) × ERels}
    [EPostsConcretization.PostFree (σc → Prop) APred (ForInStep (Option AV × βa)) (Option AV × βa)
      C A E.2]
    [EPostsConcretization.PostFree (σc → Prop) APred (Option AV × βa) AV C A E.2]
    {cinit : βc} (ainit : βa)
    {fc : Unit → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    {fa : βa → AM (ForInStep (Option AV × βa))} {ka : βa → AM AV}
    (hbody : ∀ i i', (fun s => R i s i') ⊑ wrp γ (fc () i) (fa i') (fun rc ra s => match rc with
        | .yield c' => ∃ a', R c' s a' ∧ ra = .yield (none, a')
        | .done c' => ∃ a', R c' s a' ∧ ra = .done (none, a'))
        ((fun e ra s => ∃ v, E.1 e v s ∧ ra = .done (some v, i')), E.2))
    (hk : ∀ i i', (fun s => R i s i') ⊑ wrp γ (kc i) (ka i') Q E) :
    (fun s => R cinit s ainit) ⊑ wrp γ (forIn FixLoop.mk cinit fc >>= kc)
      (forIn FixLoop.mk (none, ainit) (fun _ r => fa r.2) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)) Q E := by
  have hloop := forIn_fixLoop_exit (γ := γ) (CM := CM) (AM := AM) hγ
    (fun c (r : Option AV × βa) s => r.1 = none ∧ R c s r.2)
    (Q := fun c r s => r.1 = none ∧ R c s r.2)
    (E := ((fun e r s => ∃ v, r.1 = some v ∧ E.1 e v s), E.2))
    (cinit := cinit) (ainit := (none, ainit)) (fc := fc) (fa := fun _ r => fa r.2) fun c r => ?_
  · refine PartialOrder.rel_trans (fun s h => ⟨rfl, h⟩) (PartialOrder.rel_trans hloop
      (PartialOrder.rel_trans (wrp_mono_post ?_) (wrp_bind_of_le ?_)))
    · rintro c ⟨o, a⟩ s ⟨rfl, h⟩
      exact hk c a s h
    · intro Qa Ea
      rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
      refine Prod.mk_le _ _ _ (fun e s h => ?_)
        (PartialOrder.rel_of_eq (EPostsConcretization.PostFree.ePosts_eq (E := E.2) γ _ Qa Ea))
      simp only [Concretization.post_pi] at h ⊢
      obtain ⟨⟨_, a⟩, ⟨v, rfl, h⟩, hb⟩ := h
      simp only [MonadicWP.wp_pure_eq] at hb
      exact ⟨v, h, hb⟩
  · refine PartialOrder.rel_trans (fun s h => hbody c r.2 s h.2)
      (PartialOrder.rel_trans (wrp_mono_post ?_) (wrp_mono_epost ?_))
    · rintro (_ | _) ra s ⟨a', h, rfl⟩ <;> exact ⟨rfl, h⟩
    · refine Prod.mk_le _ _ _ (fun e ra s h => ?_) PartialOrder.rel_refl
      obtain ⟨v, h, rfl⟩ := h
      exact ⟨v, rfl, h⟩

end RefSpec

end Distillery
