module

public import Distillery.Refinement
public import Distillery.RefSpec.Basic
public import Distillery.RefSpec.Lift
public import Distillery.Tactic.Distill.Command

/-!
# Specs of the state operations under a state abstraction

The specs relate `get`, `set` and `modify` of `StateT σc CM` to the same operation of `StateT σa AM`
under `ofStateRepr view`, for a function `view : σc → σa` and all base monads `CM` and `AM` with the
same assertions `L`. The entry `PureRefinement (view s) x True Eq` relates the concrete state `s` to
the abstract state `x`. For `view := Prod.fst` and `s := (a, b)`, the simp set of the run rewrites
the entry to `PureRefinement a x True Eq`, so a read of `a` abstracts to `x`.

* `RefSpec.get_StateT` binds the abstract state `x` with its entry.
* `RefSpec.set_StateT` abstracts `view s` for the new state `s`.
* `RefSpec.modify_StateT` abstracts `view (f s)` at the current state `s` with the entry of a variable `x`.
  For `view := Prod.fst` and `f s := (s.1 + 1, 0)`, the value `s.1 + 1` abstracts to `x + 1`, and
  the abstract function is `fun x => x + 1`.

For the operations of a larger monad stack, `Distillery.RefSpec.Lift` reduces to these specs.
-/

public section

open Std.WP Lean.Order
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery

section
universe u v w'
variable {CM AM : Type → Type v} {L : Type} {CEPosts AEPosts : Type w'} {ERels : Type u} {σc σa : Type}
  {view : σc → σa} [Monad CM] [Monad AM]
  [CompleteLattice L] [CompleteLattice CEPosts] [CompleteLattice AEPosts]
  [MonadicWP CM L CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM L AEPosts] [MonadicWP.IsDistrib AM] [CompleteLattice ERels]

attribute [distill_simp] id_eq

@[distill] theorem RefSpec.get_StateT [Heyting L]
    [EPostsConcretization (σc → L) (σa → L) σa CEPosts AEPosts ERels]
    {Q : σc → σa → σc → L} {E : ERels} :
    ⦃fun s => iInf fun x : σa => ⌜PureRefinement (view s) x True Eq⌝ ⇨ Q s x s⦄
      (MonadStateOf.get : StateT σc CM σc) ⪯[ofStateRepr view] (get : StateT σa AM σa) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s => PartialOrder.rel_trans ?_ (Triple.le_wp (Spec.get_StateT (m := CM) _) s)⟩
  simp only [meet_apply, ofStateRepr_pred, StateT.wp_apply_eq, StateT.run_get, MonadicWP.wp_pure_eq,
    Concretization.post, iSup_apply]
  refine PartialOrder.rel_trans (meet_mono_left (PartialOrder.rel_trans (iInf_le _ (view s)) ?_))
    (le_iSup (fun x => Q s x s ⊓ Qa x (view s)) (view s))
  rw [CompleteLattice.ofProp_eq_top .refl]
  exact PartialOrder.rel_of_eq top_himp

variable [EPostsConcretization (σc → L) (σa → L) PUnit CEPosts AEPosts ERels]
  {Q : PUnit → PUnit → σc → L} {E : ERels}

@[distill] theorem RefSpec.set_StateT {s : σc} {x : σa} :
    ⦃fun _ => ⌜PureRefinement (view s) x True Eq⌝ ⊓ Q () () s⦄
      (set s : StateT σc CM PUnit) ⪯[ofStateRepr view] (set x : StateT σa AM PUnit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea t => PartialOrder.rel_trans ?_ (Triple.le_wp (Spec.set_StateT (m := CM) _ _) t)⟩
  simp only [meet_apply, ofStateRepr_pred, StateT.wp_apply_eq, StateT.run_set, MonadicWP.wp_pure_eq,
    Concretization.post, iSup_apply]
  refine PartialOrder.rel_trans (PartialOrder.rel_of_eq meet_assoc) ?_
  refine CompleteLattice.ofProp_meet_le fun h => ?_
  cases h.rel
  exact le_iSup (fun av => Q () av s ⊓ Qa av (view s)) ()

@[distill] theorem RefSpec.modify_StateT [LawfulMonad CM] [Heyting L] {f : σc → σc} {g : σa → σa} :
    ⦃fun s => (iInf fun x : σa => ⌜PureRefinement (view s) x True Eq⌝ ⇨
        ⌜PureRefinement (view (f s)) (g x) True Eq⌝) ⊓ Q () () (f s)⦄
      (modify f : StateT σc CM PUnit) ⪯[ofStateRepr view] (modify g : StateT σa AM PUnit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s => ?_⟩
  refine PartialOrder.rel_trans ?_ (MonadicWP.le_wp_modifyGet_StateT_apply (m := CM) _ _ _ s)
  simp only [meet_apply, ofStateRepr_pred, StateT.wp_apply_eq, StateT.run_modify, MonadicWP.wp_pure_eq,
    Concretization.post, iSup_apply]
  refine PartialOrder.rel_trans (PartialOrder.rel_of_eq meet_assoc) ?_
  refine PartialOrder.rel_trans (meet_mono_left (PartialOrder.rel_trans (iInf_le _ (view s))
    (PartialOrder.rel_of_eq (by rw [CompleteLattice.ofProp_eq_top .refl, top_himp])))) ?_
  refine CompleteLattice.ofProp_meet_le fun h => ?_
  rw [← h.rel]
  exact le_iSup (fun av => Q () av (f s) ⊓ Qa av (view (f s))) ()

end

end Distillery
