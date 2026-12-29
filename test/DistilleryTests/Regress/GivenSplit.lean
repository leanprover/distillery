import Distillery.Demonic
import Distillery.RefSpec.State
import Distillery.Tactic.Distill.Congr

/-!
# A split against a given abstract split

The concrete program branches on `bc`, and the given abstract program branches on `ba`. The entry
`PureRefinement bc ba True Eq` relates `bc` and `ba`, so the value solver proves
`(bc < n) = (ba < n)`, and both programs split on `ba < n`. One example gives the abstract
condition `ba + 1 ≤ n`, and `distill` leaves the condition `(ba < n) = (ba + 1 ≤ n)`.

In the last two examples, both programs test `n < 7`, and the abstract program decides it by
`Classical.propDecidable`, as a synthesized program does.
-/

open Std.WP Lean.Order Distillery

namespace GivenSplitTest

@[local distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

example (n bc ba : Nat) : ⦃fun _ => PureRefinement bc ba True Eq⦄
    (if bc < n then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (if ba < n then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⦃fun c a _ => c = a⦄ := by
  distill

example (n bc ba : Nat) : ⦃fun _ => PureRefinement bc ba True Eq⦄
    (if _h : bc < n then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (if _h : ba < n then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⦃fun c a _ => c = a⦄ := by
  distill

example (oc oa : Option Nat) : ⦃fun _ => PureRefinement oc oa True Eq⦄
    (match oc with | some v => pure v | none => pure 2 : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (match oa with | some v => pure v | none => pure 2 : StateT Nat Demonic Nat)
    ⦃fun c a _ => c = a⦄ := by
  distill

example (n bc ba : Nat) : ⦃fun _ => PureRefinement bc ba True Eq⦄
    (if bc < n then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (if ba + 1 ≤ n then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⦃fun c a _ => c = a⦄ := by
  distill
  guard_target =ₛ (ba < n) = (ba + 1 ≤ n)
  rfl

example (n : Nat) : ⦃⊤⦄
    (if n < 7 then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (@ite _ (n < 7) (Classical.propDecidable _) (pure 1) (pure 2) : StateT Nat Demonic Nat)
    ⦃fun c a _ => c = a⦄ := by
  distill

example (n : Nat) : ⦃⊤⦄
    (if _h : n < 7 then pure 1 else pure 2 : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (@dite _ (n < 7) (Classical.propDecidable _) (fun _ => pure 1) (fun _ => pure 2) :
      StateT Nat Demonic Nat)
    ⦃fun c a _ => c = a⦄ := by
  distill

end GivenSplitTest
