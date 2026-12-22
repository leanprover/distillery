import Distillery.Demonic
import Distillery.Tactic.Distill.Congr
import Distillery.Spec.Basic

/-!
# Two rules of equal priority with different relations

The rules `abs_add` and `add_modTwo` abstract `a + b` with the relations `Eq` and `ModTwo`, both at
the default priority. The value solver sorts its candidates by priority with a stable sort, so the
order of `abs_add` and `add_modTwo` comes from the discrimination tree alone. In `progAdd`, the
solver picks `abs_add`. If it picked `add_modTwo`, the run would fail: no rule relates the variable
`a` by `ModTwo`.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.RuleTieOrder

def ModTwo (a x : Nat) : Prop := a % 2 = x % 2

@[distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[distill_pure] distill_congr add_modTwo (· + · : Nat → Nat → Nat) : ModTwo → ModTwo → ModTwo :=
  fun a₁ x₁ a₂ x₂ h₁ h₂ => by simp only [ModTwo] at *; omega
@[distill_pure] distill_congr abs_mul (· * · : Nat → Nat → Nat)
@[distill_pure low] theorem abs_refl {c : Nat} : PureRefinement c c True Eq := fun _ => rfl

attribute [local distill] Refinement.pure_rel

def progAdd (v : Nat) : Demonic Nat := do
  let a ← pure (v * 2)
  pure (a + a)

distill_def progAddA (v : Nat) : Demonic Nat from
  ⦃(⊤ : Prop)⦄ (progAdd v) ⪯[Concretization.id] progAddA ⦃(⌜· = ·⌝)⦄ using [progAdd]

/--
info: def Distillery.RuleTieOrder.progAddA : Nat → Demonic Nat :=
fun v => do
  let x ←
    do
      Demonic.assert True
      pure (v * 2)
  Demonic.assert True
  pure (x + x)
-/
#guard_msgs in
#print progAddA

end Distillery.RuleTieOrder
