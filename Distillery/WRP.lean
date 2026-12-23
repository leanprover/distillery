module

public import Distillery.EPostsConcretization
public import Distillery.Order
public import Distillery.PureRefinement.Basic

/-!
# The weakest refinement precondition

`wrp γ c a Q E` is the weakest precondition under which the concrete program `c` refines
the abstract program `a`:

```
wrp γ c a Q E =
  ⨅ Qa Ea, γ.pred (wp a Qa Ea) ⇨ wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea)
```

For every abstract postcondition `Qa` and exception postconditions `Ea`, if `a` establishes
them, then `c` establishes their concretization. The return relation
`Q : CVal → AVal → CPred` relates returned values, and the exception relation `E` relates thrown
values.

`wrp_intro` proves `P ⊑ wrp γ c a Q E` from the transport of every `wp` fact of `a` to `c` under
`P`. `wrp_transport` transports a `wp` fact of `a` to `c`. The specs `RefSpec.*` follow the laws
of `wp`, one spec for each operation.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u u' v w w'

section
variable {CProg AProg : Type _} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [instA : WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]

/-- The weakest concrete assertion under which `c` refines `a`: every `wp` fact of `a`
transports to `c` through `γ`, `Q` and `E`. -/
noncomputable def wrp (γ : Concretization CPred APred)
    (c : CProg) (a : AProg) (Q : CVal → AVal → CPred) (E : ERels) : CPred :=
  iInf fun Qa : AVal → APred => iInf fun Ea : AEPosts =>
    γ.pred (wp a Qa Ea) ⇨ wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea)

end

section
variable {CProg AProg : Type _} {CVal AVal : Type _}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]

variable {γ : Concretization CPred APred} {P : CPred}
  {c : CProg} {a : AProg} {Q : CVal → AVal → CPred} {E : ERels}

theorem wrp_intro
    (h : ∀ (Qa : AVal → APred) (Ea : AEPosts),
      P ⊓ γ.pred (wp a Qa Ea) ⊑ wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea)) :
    P ⊑ wrp γ c a Q E :=
  le_iInf _ _ fun Qa => le_iInf _ _ fun Ea =>
    le_himp_of_meet_le_left (PartialOrder.rel_trans meet_le_comm (h Qa Ea))

theorem wrp_transport [Heyting CPred] (h : P ⊑ wrp γ c a Q E)
    (Qa : AVal → APred) (Ea : AEPosts) :
    P ⊓ γ.pred (wp a Qa Ea) ⊑ wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea) :=
  meet_le_of_le_himp
    (PartialOrder.rel_trans h (PartialOrder.rel_trans (iInf_le _ Qa) (iInf_le _ Ea)))

theorem wrp_mono_post {Q' : CVal → AVal → CPred}
    (hQ : ∀ cv av, Q cv av ⊑ Q' cv av) : wrp γ c a Q E ⊑ wrp γ c a Q' E := by
  refine iInf_mono fun Qa => iInf_mono fun Ea => ?_
  refine himp_mono_right_of_le (WP.wp_mono_post (x := c) fun cv => ?_)
  refine iSup_le _ _ fun av => ?_
  refine PartialOrder.rel_trans ?_ (le_iSup (fun av' => Q' cv av' ⊓ γ.pred (Qa av')) av)
  exact meet_mono_left (hQ cv av)

theorem wrp_mono_epost {E' : ERels} (hE : E ⊑ E') : wrp γ c a Q E ⊑ wrp γ c a Q E' :=
  iInf_mono fun Qa => iInf_mono fun Ea => himp_mono_right_of_le
    (WP.wp_mono_epost (x := c) (EPostsConcretization.ePosts_mono γ Qa Ea hE))

end

theorem wrp_transport_apply {CProg AProg : Type _} {CVal AVal σ : Type _} {APred : Type w}
    {CEPosts AEPosts : Type w'} {ERels : Type u} [CompleteLattice APred]
    [CompleteLattice CEPosts] [CompleteLattice AEPosts] [WP CProg CVal (σ → Prop) CEPosts]
    [WP AProg AVal APred AEPosts] [CompleteLattice ERels]
    [EPostsConcretization (σ → Prop) APred AVal CEPosts AEPosts ERels]
    {γ : Concretization (σ → Prop) APred} {c : CProg} {a : AProg} {Q : CVal → AVal → σ → Prop}
    {E : ERels} {s : σ} {Qa : AVal → APred} {Ea : AEPosts}
    (h : wrp γ c a Q E s) (ha : γ.pred (wp a Qa Ea) s) :
    wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea) s :=
  wrp_transport (P := wrp γ c a Q E) PartialOrder.rel_refl Qa Ea s
    (by rw [meet_apply, meet_prop_eq_and]; exact ⟨h, ha⟩)

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u} {CV AV CV₂ AV₂ : Type w}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

theorem RefSpec.pure {cv : CV} {av : AV} {P : Prop} {R : CV → AV → Prop}
    (_h : PureRefinement cv av P R) (_hP : P) {Q : CV → AV → CPred} {E : ERels} :
    Q cv av ⊑ wrp γ (pure cv : CM CV) (pure av : AM AV) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  refine PartialOrder.rel_trans (le_meet _ _ _ (meet_le_left _ _)
    (PartialOrder.rel_trans (meet_le_right _ _)
      (γ.pred_mono (PartialOrder.rel_of_eq (MonadicWP.wp_pure_eq (m := AM) av Qa Ea))))) ?_
  exact PartialOrder.rel_trans (le_iSup (fun av' => Q cv av' ⊓ γ.pred (Qa av')) av)
    (MonadicWP.le_wp_pure cv (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea))

theorem wrp_pure {Q : CV → AV → CPred} {E : ERels} (cv : CV) (av : AV) :
    Q cv av ⊑ wrp γ (Pure.pure cv : CM CV) (Pure.pure av : AM AV) Q E :=
  RefSpec.pure (P := True) (R := fun _ _ => True) (fun _ => trivial) trivial

theorem RefSpec.pure_forInStep {βc βa : Type w}
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels]
    {Q : ForInStep βc → ForInStep βa → CPred} {E : ERels} (c : ForInStep βc) (a : ForInStep βa) :
    Q c a ⊑ wrp γ (Pure.pure c : CM (ForInStep βc)) (Pure.pure a : AM (ForInStep βa)) Q E :=
  wrp_pure c a

theorem wrp_bind_of_le [Heyting CPred] {ERels₂ : Type u'} [CompleteLattice ERels₂]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels₂]
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {Q : CV₂ → AV₂ → CPred} {E₁ : ERels} {E : ERels₂}
    (hE : ∀ (Qa : AV₂ → APred) (Ea : AEPosts),
      EPostsConcretization.ePosts (CEPosts := CEPosts) γ E₁ (fun av => wp (a₂ av) Qa Ea) Ea ⊑
        EPostsConcretization.ePosts (CEPosts := CEPosts) γ E Qa Ea) :
    wrp γ c₁ a₁ (fun cv av => wrp γ (c₂ cv) (a₂ av) Q E) E₁ ⊑
      wrp γ (c₁ >>= c₂) (a₁ >>= a₂) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  refine PartialOrder.rel_trans (le_meet _ _ _ (meet_le_left _ _)
    (PartialOrder.rel_trans (meet_le_right _ _)
      (γ.pred_mono (PartialOrder.rel_of_eq (MonadicWP.wp_bind_eq a₁ a₂ Qa Ea))))) ?_
  refine PartialOrder.rel_trans
    (meet_le_of_le_himp
      (PartialOrder.rel_trans (iInf_le _ (fun av => wp (a₂ av) Qa Ea)) (iInf_le _ Ea))) ?_
  refine PartialOrder.rel_trans (WP.wp_mono_epost (x := c₁) (hE Qa Ea)) ?_
  refine PartialOrder.rel_trans
    (WP.wp_mono_post (x := c₁)
      (post' := fun cv => wp (c₂ cv) (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea)) ?_)
    (MonadicWP.wp_wp_le_wp_bind c₁ c₂ (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea))
  intro cv
  show iSup (fun av => wrp γ (c₂ cv) (a₂ av) Q E ⊓ γ.pred (wp (a₂ av) Qa Ea)) ⊑ _
  refine iSup_le _ _ fun av => ?_
  exact meet_le_of_le_himp
    (PartialOrder.rel_trans (iInf_le _ Qa) (iInf_le _ Ea))

theorem RefSpec.bind [Heyting CPred]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels]
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {Q : CV₂ → AV₂ → CPred} {E : ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ CEPosts AEPosts E] :
    wrp γ c₁ a₁ (fun cv av => wrp γ (c₂ cv) (a₂ av) Q E) E ⊑
      wrp γ (c₁ >>= c₂) (a₁ >>= a₂) Q E :=
  wrp_bind_of_le fun Qa Ea => PartialOrder.rel_of_eq
    (EPostsConcretization.PostFree.ePosts_eq (E := E) γ _ Qa Ea)

omit [Monad AM] [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] in
theorem wrp_bind_assoc [LawfulMonad CM] {CV₃ : Type w} {c₁ : CM CV}
    {c₂ : CV → CM CV₂} {c₃ : CV₂ → CM CV₃}
    {a : AM AV} {Q : CV₃ → AV → CPred} {E : ERels} :
    wrp γ (c₁ >>= (c₂ >=> c₃)) a Q E ⊑ wrp γ ((c₁ >>= c₂) >>= c₃) a Q E := by
  have h : (c₁ >>= c₂) >>= c₃ = c₁ >>= (c₂ >=> c₃) := bind_assoc c₁ c₂ c₃
  rw [h]

theorem RefSpec.kleisli [Heyting CPred]
    [EPostsConcretization CPred APred AV₂ CEPosts AEPosts ERels]
    {CV₃ : Type w}
    {c₂ : CV → CM CV₂} {c₃ : CV₂ → CM CV₃} {x : CV} {a₁ : AM AV} {a₂ : AV → AM AV₂}
    {Q : CV₃ → AV₂ → CPred} {E : ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ CEPosts AEPosts E] :
    wrp γ (c₂ x) a₁ (fun cv av => wrp γ (c₃ cv) (a₂ av) Q E) E ⊑
      wrp γ ((c₂ >=> c₃) x) (a₁ >>= a₂) Q E :=
  RefSpec.bind

end

/-! ## Stutter steps

Under `ofStateRepr f`, a concrete step with no abstract counterpart is a stutter step: it leaves
`f` of the state unchanged. In `wrp_stutter`, the step `c₁` precedes the refinement of `c₂` by
`a`. In `wrp_stutter_pure`, the step `c` returns a value that `pure av` relates to by `Q`. -/

section
open Concretization (ofStateRepr ofStateRepr_pred post_pi)
variable {Cσ Aσ : Type w} {CE : Type w'} {AProg : Type _} {AV : Type _} {AE : Type _}
  {ERels : Type u} [CompleteLattice CE] [CompleteLattice AE] [CompleteLattice ERels]
  [WP AProg AV (Aσ → Prop) AE] [EPostsConcretization (Cσ → Prop) (Aσ → Prop) AV CE AE ERels]

theorem wrp_stutter {CM : Type w → Type v} [Monad CM] [MonadicWP CM (Cσ → Prop) CE]
    [MonadicWP.IsLaxDistrib CM] {CV CV₂ : Type w} (f : Cσ → Aσ) (c₁ : CM CV) (c₂ : CV → CM CV₂)
    (a : AProg) (Q : CV₂ → AV → Cσ → Prop) (E : ERels) :
    (fun s => wp c₁ (fun v s' => f s' = f s ∧ wrp (ofStateRepr f) (c₂ v) a Q E s') ⊥ s)
      ⊑ wrp (ofStateRepr f) (c₁ >>= c₂) a Q E := by
  refine wrp_intro fun Qa Ea s hs => ?_
  simp only [meet_apply, meet_prop_eq_and] at hs
  obtain ⟨h, ha⟩ := hs
  refine MonadicWP.wp_wp_le_wp_bind c₁ c₂ _ _ s (WP.wp_mono (x := c₁) ?_ (bot_le _) s h)
  rintro v s' ⟨hf, hw⟩
  refine wrp_transport (P := wrp (ofStateRepr f) (c₂ v) a Q E) PartialOrder.rel_refl Qa Ea s' ?_
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at ha ⊢
  rw [hf]
  exact ⟨hw, ha⟩

theorem wrp_stutter_pure {CProg : Type _} {CV : Type _} [WP CProg CV (Cσ → Prop) CE]
    {AM : Type _ → Type _} [Monad AM] [MonadicWP AM (Aσ → Prop) AE] [MonadicWP.IsDistrib AM]
    (f : Cσ → Aσ) (c : CProg) (av : AV) (Q : CV → AV → Cσ → Prop) (E : ERels) :
    (fun s => wp c (fun v s' => f s' = f s ∧ Q v av s') ⊥ s)
      ⊑ wrp (ofStateRepr f) c (pure av : AM AV) Q E := by
  refine wrp_intro fun Qa Ea s hs => ?_
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_pure_eq] at hs
  obtain ⟨h, ha⟩ := hs
  refine WP.wp_mono (x := c) ?_ (bot_le _) s h
  rintro v s' ⟨hf, hq⟩
  simp only [post_pi, ofStateRepr_pred]
  exact ⟨av, hq, by rw [hf]; exact ha⟩

end

/-! ## The exit layer

A layer `εc` that only the concrete program has returns its exceptions as abstract values. Its
exception relation `E.1 ec av` relates a concrete thrown value `ec` to an abstract return value
`av`. In `c₁ >>= c₂`, the program `c₁` exits under the relation `⊥`: an exit of `c₁` has no
abstract counterpart in `a₁`, whose values feed `a₂`. `RefSpec.throw_exit` exits: `throw ec`
refines `pure av` under the relation `E.1 ec av`. -/

theorem RefSpec.bind_exit {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'}
    {A : Type (max w w')}
    {ERels : Type u} {εc CV AV CV₂ AV₂ : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
    [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    [EPostsConcretization CPred APred AV₂ C A ERels]
    {γ : Concretization CPred APred} [Heyting CPred]
    {c₁ : CM CV} {a₁ : AM AV} {c₂ : CV → CM CV₂} {a₂ : AV → AM AV₂}
    {Q : CV₂ → AV₂ → CPred} {E : (εc → AV₂ → CPred) × ERels}
    [EPostsConcretization.PostFree CPred APred AV AV₂ C A E.2] :
    wrp γ c₁ a₁ (fun cv av => wrp γ (c₂ cv) (a₂ av) Q E) ((⊥, E.2) : (εc → AV → CPred) × ERels) ⊑
      wrp γ (c₁ >>= c₂) (a₁ >>= a₂) Q E := by
  refine wrp_bind_of_le fun Qa Ea => ?_
  rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
  refine Prod.mk_le _ _ _ ?_ ?_
  · intro ec
    refine iSup_le _ _ fun av => ?_
    simp only [bot_apply]
    exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)
  · exact PartialOrder.rel_of_eq (EPostsConcretization.PostFree.ePosts_eq (E := E.2) γ _ Qa Ea)

theorem RefSpec.throw_exit {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'}
    {A : Type (max w w')}
    {ERels : Type u} {εc CV AV : Type w}
    [Monad CM] [Monad AM]
    [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice C] [CompleteLattice A]
    [MonadicWP CM CPred C] [MonadicWP.IsLaxDistrib CM]
    [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
    [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
    {γ : Concretization CPred APred} {Q : CV → AV → CPred} {E : (εc → AV → CPred) × ERels}
    (ec : εc) (av : AV) :
    E.1 ec av ⊑ wrp γ (throw ec : ExceptT εc CM CV) (Pure.pure av : AM AV) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  rw [MonadicWP.wp_pure_eq]
  refine PartialOrder.rel_trans ?_
    (MonadicWP.le_wp_throw_ExceptT_apply (m := CM) (α := CV) (post := γ.post Q Qa)
      (eposts := EPostsConcretization.ePosts γ E Qa Ea) ec)
  rw [EPostsConcretization.ePosts_cons_exit]
  exact le_iSup (fun av' => E.1 ec av' ⊓ γ.pred (Qa av')) av

/-! ## Exceptions -/

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  {εc εa CV AV : Type w}
  [CompleteLattice ERels] [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}
  {Q : CV → AV → CPred} {E : (εc → εa → CPred) × ERels}

theorem RefSpec.throw_ExceptT (ec : εc) (ea : εa) :
    E.1 ec ea ⊑ wrp γ (throw ec : ExceptT εc CM CV) (throw ea : ExceptT εa AM AV) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  have ha : wp (throw ea : ExceptT εa AM AV) Qa Ea ⊑ Ea.1 ea :=
    PartialOrder.rel_of_eq <| (ExceptT.wp_apply_eq _ Qa Ea).trans <|
      MonadicWP.wp_pure_eq (m := AM) (Except.error ea) (pushExcept Qa Ea.1) Ea.2
  refine PartialOrder.rel_trans (meet_mono_right (γ.pred_mono ha)) ?_
  exact PartialOrder.rel_trans (le_iSup (fun ea' => E.1 ec ea' ⊓ γ.pred (Ea.1 ea')) ea)
    (MonadicWP.le_wp_throw_ExceptT_apply (m := CM) (α := CV) (post := γ.post Q Qa)
      (eposts := EPostsConcretization.ePosts γ E Qa Ea) ec)

end

/-! ## Exceptions, for `Except` -/

section
variable {εc εa CV AV : Type}
  {γ : Concretization Prop Prop}

theorem RefSpec.throw_Except {Q : CV → AV → Prop} {E : εc → εa → Prop} (ec : εc) (ea : εa) :
    E ec ea ⊑
      wrp γ (MonadExceptOf.throw ec : Except εc CV)
        (MonadExceptOf.throw ea : Except εa AV) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  simp only [MonadicWP.wp_throw_Except_apply_eq, EPostsConcretization.ePosts_fun]
  exact le_iSup_of_le ea PartialOrder.rel_refl

theorem RefSpec.tryCatch_Except {Q : CV → AV → Prop} {E : εc → εa → Prop}
    {cx : Except εc CV} {ax : Except εa AV}
    {ch : εc → Except εc CV} {ah : εa → Except εa AV} :
    wrp γ cx ax Q (fun ec ea => wrp γ (ch ec) (ah ea) Q E) ⊑
      wrp γ (MonadExceptOf.tryCatch cx ch) (MonadExceptOf.tryCatch ax ah) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  simp only [MonadicWP.wp_tryCatch_Except_apply_eq]
  refine PartialOrder.rel_trans
    (meet_le_of_le_himp
      (PartialOrder.rel_trans (iInf_le _ Qa)
        (iInf_le _ (fun ea => wp (ah ea) Qa Ea)))) ?_
  refine WP.wp_mono (x := cx) PartialOrder.rel_refl ?_
  intro ec
  show iSup (fun ea => wrp γ (ch ec) (ah ea) Q E ⊓ γ.pred (wp (ah ea) Qa Ea)) ⊑ _
  refine iSup_le _ _ fun ea => ?_
  exact meet_le_of_le_himp
    (PartialOrder.rel_trans (iInf_le _ Qa) (iInf_le _ Ea))

end

end Distillery
