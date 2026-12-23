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
`P`. `wrp_transport` transports a `wp` fact of `a` to `c`. `wrp_pure` and `wrp_bind_of_le` are
the laws of `pure` and of `bind`.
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

theorem wrp_pure {Q : CV → AV → CPred} {E : ERels} (cv : CV) (av : AV) :
    Q cv av ⊑ wrp γ (Pure.pure cv : CM CV) (Pure.pure av : AM AV) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  refine PartialOrder.rel_trans (le_meet _ _ _ (meet_le_left _ _)
    (PartialOrder.rel_trans (meet_le_right _ _)
      (γ.pred_mono (PartialOrder.rel_of_eq (MonadicWP.wp_pure_eq (m := AM) av Qa Ea))))) ?_
  exact PartialOrder.rel_trans (le_iSup (fun av' => Q cv av' ⊓ γ.pred (Qa av')) av)
    (MonadicWP.le_wp_pure cv (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea))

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

end

end Distillery
