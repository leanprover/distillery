import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.Tactic.Distill.Congr

/-!
# A hole at a local definition

The argument `m` of the abstract function `?g` and of the abstract program `?p` is a local definition
`m := n + 1`, which is a constant for the hole. At `?p m`, the run assigns a constant function. The goal
`m + m = ?g m` has more than one solution, and stays open.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)

namespace LetHoleArgTest

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

example (n : Nat) : let m := n + 1; ∃ p : Nat → StateT Nat Demonic Unit,
    ⦃fun _ : Nat => True⦄ (set (m + m) : StateT Nat Demonic Unit) ⪯[ofStateRepr id] (p m)
      ⦃fun _ _ _ => True⦄ := by
  intro m
  apply Exists.intro
  distill

example (n : Nat) : let m := n + 1; ∃ g : Nat → Nat,
    ⦃fun _ : Nat => True⦄ (set (m + m) : StateT Nat Demonic Unit) ⪯[ofStateRepr id]
      (set (g m) : StateT Nat Demonic Unit) ⦃fun _ _ _ => True⦄ := by
  intro m
  apply Exists.intro
  distill
  exact (rfl : m + m = (fun k => k + k) m)

example (m : Nat) : ∃ g : Nat → Nat,
    ⦃fun _ : Nat => True⦄ (set (m + m) : StateT Nat Demonic Unit) ⪯[ofStateRepr id]
      (set (g m) : StateT Nat Demonic Unit) ⦃fun _ _ _ => True⦄ := by
  apply Exists.intro
  distill

/-! ## An abstract function that needs a hidden component of the state

The abstract state is the first component `t.1`, and the new first component is `t.2`. -/

noncomputable def hidden : StateT (Nat × Nat) Demonic Unit := modify fun t => (t.2, t.1)

/--
error: distill: the synthesized abstract program mentions a variable that the run introduced, such as the concrete state:
  fun x => b✝
-/
#guard_msgs in
distill_def hiddenA : StateT Nat Demonic Unit from
  ⦃fun _ => True⦄ hidden ⪯[ofStateRepr Prod.fst] hiddenA ⦃fun _ _ _ => True⦄
  using [hidden]

end LetHoleArgTest
