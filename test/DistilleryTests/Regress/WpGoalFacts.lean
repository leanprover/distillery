import Distillery

/-!
# The facts of a `wrp` goal in its `wp` goals

The split of the program `branch o` gives the hypothesis `o = some v`. The spec of `check o` leaves a `wp`
goal, in which core's `solve` reduces the `match` on `o` with this hypothesis, as `vcgen` does. So no
condition with the hypotheses `o = some v` and `o = none` remains.

The test pins `Scope.toCore` of the deviation "one worklist for `wrp` and `wp` goals" (`D1`) of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Concretization

namespace WpGoalFacts

abbrev M := StateT Nat Demonic

@[local distill_pure] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl

def check (o : Option Nat) : M Unit := match o with | some _ => pure () | none => Demonic.fail

@[local distill high] theorem RefSpec.check {β AV : Type} (o : Option Nat) (k : Unit → M β)
    (a : StateT Nat Demonic AV) (Q : β → AV → Nat → Prop) (E : EStack⟨⟩) :
    ⦃fun s => wp (check o) (fun u s' => id s' = id s ∧ wrp (ofStateRepr id) (k u) a Q E s') E s⦄
      (check o >>= k) ⪯[ofStateRepr id] a ⦃Q; E⦄ :=
  Refinement.stutter (R := fun u => wrp (ofStateRepr id) (k u) a Q E)
    (fun X => ⟨fun s hs => by
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
      refine WP.wp_mono (x := WpGoalFacts.check o) (fun u s' h => ?_) PartialOrder.rel_refl s hs.1
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨h.2, h.1 ▸ hs.2⟩⟩)
    fun _ => ⟨PartialOrder.rel_refl⟩

def branch (o : Option Nat) : M Nat := match o with | some _ => check o >>= fun _ => pure 1 | none => pure 0

example (o : Option Nat) :
    ⦃(⊤ : Nat → Prop)⦄ (branch o) ⪯[ofStateRepr id]
      (match o with | some _ => pure 1 | none => pure 0 : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill [branch, check]

/-! The attribute `@[distill]` on a definition unfolds it, and on an equation it rewrites the program, as
`@[spec]` does. -/

attribute [local distill] branch

def branchTwin (o : Option Nat) : M Nat := branch o

@[local distill] theorem branchTwin_eq (o : Option Nat) : branchTwin o = branch o := rfl

example (o : Option Nat) :
    ⦃(⊤ : Nat → Prop)⦄ (branchTwin o) ⪯[ofStateRepr id]
      (match o with | some _ => pure 1 | none => pure 0 : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill [check]

end WpGoalFacts
