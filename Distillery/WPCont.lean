module

public import Std.WP
import all Init.Internal.Order.Basic

/-!
# Continuity of `wp`

`WPCont Prog` relates the `CCPO` of a program type `Prog` to its `WP` interpretation. For a chain
`ch` of programs, `wp` of the supremum is below every upper bound `R` of the `wp`s of the chain:

```
(∀ x, ch x → wp x Q E ⊑ R) → wp (CCPO.csup hch) Q E ⊑ R
```

On a complete lattice of assertions, `WPCont.wp_csup` states this for the least upper bound:

```
wp (CCPO.csup hch) Q E ⊑ ⨆ x : {x // ch x}, wp x.1 Q E
```

A `partial_fixpoint` definition is the supremum of a chain of its finite unfoldings, so fixpoint
induction over it needs this fact. `StateT` and `ExceptT` lift `WPCont` from the base
program type.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

/-- `wp` of the supremum of a chain of programs is below every upper bound of their `wp`s. -/
class WPCont (Prog : Type u) {Value : outParam (Type v)} {Pred : outParam (Type w)}
    {EPosts : outParam (Type w')} [CCPO Prog] [PartialOrder Pred] [PartialOrder EPosts]
    [WP Prog Value Pred EPosts] : Prop where
  wp_csup_le {ch : Prog → Prop} (hch : chain ch) (Q : Value → Pred) (E : EPosts) {R : Pred}
    (h : ∀ x, ch x → wp x Q E ⊑ R) : wp (CCPO.csup hch) Q E ⊑ R

theorem admissible_iff {α : Type u} [CCPO α] {P : α → Prop} :
    admissible P ↔ ∀ (c : α → Prop) (hc : chain c), (∀ x, c x → P x) → P (CCPO.csup hc) :=
  Iff.rfl

theorem WPCont.wp_csup {Prog : Type u} {Value : Type v} {Pred : Type w} {EPosts : Type w'}
    [CCPO Prog] [CompleteLattice Pred] [CompleteLattice EPosts] [WP Prog Value Pred EPosts]
    [WPCont Prog] {ch : Prog → Prop} (hch : chain ch) (Q : Value → Pred) (E : EPosts) :
    wp (CCPO.csup hch) Q E ⊑ iSup fun x : {x // ch x} => wp x.1 Q E :=
  WPCont.wp_csup_le hch Q E fun x hx => le_iSup (fun x : {x // ch x} => wp x.1 Q E) ⟨x, hx⟩

theorem admissible_wp_imp {Prog : Type u} {Value : Type v} {σ : Type w} {EPosts : Type w'}
    [CCPO Prog] [PartialOrder EPosts] [WP Prog Value (σ → Prop) EPosts] [WPCont Prog]
    (Q : Value → σ → Prop) (E : EPosts) (s : σ) (R : Prop) :
    admissible fun u : Prog => wp u Q E s → R := by
  refine admissible_iff.mpr fun ch hch hall hw => ?_
  obtain ⟨u, hu, hwu⟩ := WPCont.wp_csup_le hch Q E
    (R := fun s => ∃ u, ch u ∧ wp u Q E s) (fun u hu s hwu => ⟨u, hu, hwu⟩) s hw
  exact hall u hu hwu

end Distillery

open Distillery

instance {σ α : Type u} {m : Type u → Type v} [CCPO (m (α × σ))] : CCPO (StateT σ m α) :=
  instCCPOPi

instance {ε α : Type u} {m : Type u → Type v} [CCPO (m (Except ε α))] : CCPO (ExceptT ε m α) :=
  inferInstanceAs (CCPO (m (Except ε α)))

private theorem wp_stateT_eq {σ α : Type u} {m : Type u → Type v} {Pred : Type w}
    {EPosts : Type w'} [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (α × σ)) (α × σ) Pred EPosts] (x : StateT σ m α) (Q : α → σ → Pred) (E : EPosts)
    (s : σ) : wp x Q E s = wp (x s) (fun p : α × σ => Q p.1 p.2) E :=
  PredTrans.apply_pushArg _ Q E s

private theorem csup_apply {σ : Type u} {β : Type v} [CCPO β] {c : (σ → β) → Prop}
    (hc : chain c) (s : σ) : CCPO.csup hc s = CCPO.csup (chain_apply hc s) :=
  PartialOrder.rel_antisymm
    (csup_le hc (fun _ hf s' => le_csup (chain_apply hc s') ⟨_, hf, rfl⟩) s)
    (csup_le (chain_apply hc s) fun _ ⟨_, hf, h⟩ => h ▸ le_csup hc hf s)

private theorem wp_exceptT_eq {ε α : Type u} {m : Type u → Type v} {Pred : Type w}
    {EPosts : Type w'} [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (Except ε α)) (Except ε α) Pred EPosts] (x : ExceptT ε m α) (Q : α → Pred)
    (E : (ε → Pred) × EPosts) : wp x Q E = wp x.run (pushExcept Q E.1) E.2 :=
  PredTrans.apply_pushExceptT _ Q E

instance {σ α : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'}
    [CCPO (m (α × σ))] [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (α × σ)) (α × σ) Pred EPosts] [WPCont (m (α × σ))] : WPCont (StateT σ m α) where
  wp_csup_le {ch} hch Q E {R} h s := by
    rw [wp_stateT_eq, csup_apply]
    refine WPCont.wp_csup_le (chain_apply hch s) _ E ?_
    rintro _ ⟨f, hf, rfl⟩
    simpa only [wp_stateT_eq] using h f hf s

instance {ε α : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'}
    [∀ α, CCPO (m α)] [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (Except ε α)) (Except ε α) Pred EPosts] [WPCont (m (Except ε α))] :
    WPCont (ExceptT ε m α) where
  wp_csup_le hch Q E _ h := by
    rw [wp_exceptT_eq]
    exact WPCont.wp_csup_le (Prog := m (Except ε α)) hch _ E.2 fun x hx => by
      simpa only [wp_exceptT_eq, ExceptT.run] using h x hx
