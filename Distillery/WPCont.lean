import Std.WP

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
induction over it needs this fact. `StateT`, `ExceptT` and `OptionT` lift `WPCont` from the base
program type.
-/

open Std.WP Lean.Order

namespace Distillery

universe u v w w'

/-- `wp` of the supremum of a chain of programs is below every upper bound of their `wp`s. -/
class WPCont (Prog : Type u) {Value : outParam (Type v)} {Pred : outParam (Type w)}
    {EPosts : outParam (Type w')} [CCPO Prog] [PartialOrder Pred] [PartialOrder EPosts]
    [WP Prog Value Pred EPosts] : Prop where
  wp_csup_le {ch : Prog → Prop} (hch : chain ch) (Q : Value → Pred) (E : EPosts) {R : Pred}
    (h : ∀ x, ch x → wp x Q E ⊑ R) : wp (CCPO.csup hch) Q E ⊑ R

theorem WPCont.wp_csup {Prog : Type u} {Value : Type v} {Pred : Type w} {EPosts : Type w'}
    [CCPO Prog] [CompleteLattice Pred] [CompleteLattice EPosts] [WP Prog Value Pred EPosts]
    [WPCont Prog] {ch : Prog → Prop} (hch : chain ch) (Q : Value → Pred) (E : EPosts) :
    wp (CCPO.csup hch) Q E ⊑ iSup fun x : {x // ch x} => wp x.1 Q E :=
  WPCont.wp_csup_le hch Q E fun x hx => le_iSup (fun x : {x // ch x} => wp x.1 Q E) ⟨x, hx⟩

end Distillery

open Distillery

instance {σ α : Type u} {m : Type u → Type v} [CCPO (m (α × σ))] : CCPO (StateT σ m α) :=
  instCCPOPi

instance {ε α : Type u} {m : Type u → Type v} [CCPO (m (Except ε α))] : CCPO (ExceptT ε m α) :=
  inferInstanceAs (CCPO (m (Except ε α)))

instance {σ α : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'}
    [CCPO (m (α × σ))] [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (α × σ)) (α × σ) Pred EPosts] [WPCont (m (α × σ))] : WPCont (StateT σ m α) where
  wp_csup_le {ch} hch Q E {R} h s := by
    change wp ((CCPO.csup hch : StateT σ m α) s) (fun p : α × σ => Q p.1 p.2) E ⊑ R s
    rw [← fun_csup_eq ch hch]
    refine WPCont.wp_csup_le (chain_apply hch s) _ E ?_
    rintro _ ⟨f, hf, rfl⟩
    exact h f hf s

instance {ε α : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'}
    [∀ α, CCPO (m α)] [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (Except ε α)) (Except ε α) Pred EPosts] [WPCont (m (Except ε α))] :
    WPCont (ExceptT ε m α) where
  wp_csup_le hch _ E _ h := WPCont.wp_csup_le (Prog := m (Except ε α)) hch _ E.2 h

instance {α : Type u} {m : Type u → Type v} {Pred : Type u} {EPosts : Type w'}
    [∀ α, CCPO (m α)] [PartialOrder Pred] [PartialOrder EPosts]
    [WP (m (Option α)) (Option α) Pred EPosts] [WPCont (m (Option α))] :
    WPCont (OptionT m α) where
  wp_csup_le hch _ E _ h := WPCont.wp_csup_le (Prog := m (Option α)) hch _ E.2 h
