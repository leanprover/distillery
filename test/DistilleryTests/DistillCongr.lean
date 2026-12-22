import Distillery.Demonic
import Distillery.Tactic.Distill.Congr
import Distillery.Spec.Basic

/-!
# Rules of the command `distill_congr`

`distill_congr n t` declares the `PureRefinement` rule `n` for the function `t`. The test pins the
rules of a constant of arity 1 and 3, of an operator of arity 2 with an ascribed type, of a function
with a fixed argument from a `variable`, and of a relation form. It pins the errors for a function
with holes and for a body without a constant head. The modifiers `private` and `protected` act as
on `theorem`.

The test also pins the registration of a rule by its attribute:

* The rule `Succ.abs_succ` of `Nat.succ` is scoped. A run of `distill` fails outside the namespace
  `Succ`, and abstracts the program after `open Succ`.
* The rule `abs_mod` has no attribute. A run fails until `attribute [distill_pure] abs_mod`.
* The rule `abs_sub` is local to a section. A run succeeds in the section and fails after it.
* The rules `abs_succ_low` and `abs_succ_high` relate the argument by `Flip`, for which no rule
  exists. With priority `low`, `Succ.abs_succ` wins and the run succeeds. With priority `high`,
  `abs_succ_high` wins and the run fails on the argument.
-/

open Std.WP Lean.Order Distillery

namespace DistillCongrTest

def mix (a b c : Nat) : Nat := a + b * c

namespace Succ

@[scoped distill_pure] distill_congr abs_succ Nat.succ

end Succ

@[distill_pure] distill_congr abs_mul (· * · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_mix mix
@[distill_pure] distill_congr abs_pair Prod.mk

/--
info: DistillCongrTest.Succ.abs_succ {a₁ x₁ : Nat} {P₁ : Prop} (h₁ : PureRefinement a₁ x₁ P₁ Eq) :
  PureRefinement a₁.succ x₁.succ P₁ Eq
-/
#guard_msgs in
#check Succ.abs_succ

/--
info: DistillCongrTest.abs_mul {a₁ x₁ a₂ x₂ : Nat} {P₁ P₂ : Prop} (h₁ : PureRefinement a₁ x₁ P₁ Eq)
  (h₂ : PureRefinement a₂ x₂ P₂ Eq) : PureRefinement (a₁ * a₂) (x₁ * x₂) (P₁ ∧ P₂) Eq
-/
#guard_msgs in
#check abs_mul

/--
info: DistillCongrTest.abs_mix {a₁ x₁ a₂ x₂ a₃ x₃ : Nat} {P₁ P₂ P₃ : Prop} (h₁ : PureRefinement a₁ x₁ P₁ Eq)
  (h₂ : PureRefinement a₂ x₂ P₂ Eq) (h₃ : PureRefinement a₃ x₃ P₃ Eq) :
  PureRefinement (mix a₁ a₂ a₃) (mix x₁ x₂ x₃) (P₁ ∧ P₂ ∧ P₃) Eq
-/
#guard_msgs in
#check abs_mix

section
variable (k : Nat)

@[distill_pure] distill_congr abs_shiftRight (Nat.shiftRight · k)

end

/--
info: DistillCongrTest.abs_shiftRight {k : Nat} {a₁ x₁ : Nat} {P₁ : Prop} (h₁ : PureRefinement a₁ x₁ P₁ Eq) :
  PureRefinement (a₁.shiftRight k) (x₁.shiftRight k) P₁ Eq
-/
#guard_msgs in
#check abs_shiftRight

def ModTwo (a x : Nat) : Prop := a % 2 = x % 2

@[distill_pure] distill_congr add_modTwo (· + · : Nat → Nat → Nat) : ModTwo → ModTwo → ModTwo :=
  fun a₁ x₁ a₂ x₂ h₁ h₂ => by simp only [ModTwo] at *; omega

/--
info: DistillCongrTest.add_modTwo {a₁ x₁ a₂ x₂ : Nat} {P₁ P₂ : Prop} (h₁ : PureRefinement a₁ x₁ P₁ ModTwo)
  (h₂ : PureRefinement a₂ x₂ P₂ ModTwo) : PureRefinement (a₁ + a₂) (x₁ + x₂) (P₁ ∧ P₂) ModTwo
-/
#guard_msgs in
#check add_modTwo

namespace Vis

private distill_congr abs_pred Nat.pred
protected distill_congr abs_div (· / · : Nat → Nat → Nat)

end Vis

/--
info: DistillCongrTest.Vis.abs_pred {a₁ x₁ : Nat} {P₁ : Prop} (h₁ : PureRefinement a₁ x₁ P₁ Eq) :
  PureRefinement a₁.pred x₁.pred P₁ Eq
-/
#guard_msgs in
open Vis in #check abs_pred

/-- error: Unknown identifier `abs_div` -/
#guard_msgs in
open Vis in #check abs_div

/--
error: distill_congr: the function
  fun x1 x2 => x1 + x2
has holes. Ascribe its type.
-/
#guard_msgs in
distill_congr abs_hole (· + ·)

/--
error: distill_congr: the body
  x
of the function has no constant head
-/
#guard_msgs in
distill_congr abs_id (fun (x : Nat) => x)

@[distill_pure low] theorem abs_refl {c : Nat} : PureRefinement c c True Eq := fun _ => rfl

attribute [local distill] Refinement.pure_rel

def prog (v : Nat) : Demonic (Nat × Nat) := do
  let a ← pure (v * 2)
  pure (Nat.succ a, a)

-- `abs_refl` applies to no term that mentions the variable of an entry, so the run needs the
-- rule of `Nat.succ`, which is scoped to `DistillCongrTest.Succ`.
/--
error: distill: no `@[distill_pure]` rule abstracts
  x✝³.succ
-/
#guard_msgs in
distill_def progB (v : Nat) : Demonic (Nat × Nat) from
  ⦃(⊤ : Prop)⦄ (prog v) ⪯[Concretization.id] progB ⦃(⌜· = ·⌝)⦄
  using [prog]

open Succ in
distill_def progA (v : Nat) : Demonic (Nat × Nat) from
  ⦃(⊤ : Prop)⦄ (prog v) ⪯[Concretization.id] progA ⦃(⌜· = ·⌝)⦄
  using [prog]

/--
info: def DistillCongrTest.progA : Nat → Demonic (Nat × Nat) :=
fun v => do
  let x ←
    do
      Demonic.assert True
      pure (v * 2)
  Demonic.assert True
  pure (x.succ, x)
-/
#guard_msgs in
#print progA

/-! ## A rule without attribute -/

distill_congr abs_mod (· % · : Nat → Nat → Nat)

def progMod (v : Nat) : Demonic Nat := do
  let a ← pure (v * 2)
  pure (a % a)

/--
error: distill: no `@[distill_pure]` rule abstracts
  x✝³ % x✝³
-/
#guard_msgs in
distill_def progModB (v : Nat) : Demonic Nat from
  ⦃(⊤ : Prop)⦄ (progMod v) ⪯[Concretization.id] progModB ⦃(⌜· = ·⌝)⦄
  using [progMod]

attribute [distill_pure] abs_mod

distill_def progModA (v : Nat) : Demonic Nat from
  ⦃(⊤ : Prop)⦄ (progMod v) ⪯[Concretization.id] progModA ⦃(⌜· = ·⌝)⦄
  using [progMod]

/-! ## A local rule -/

def progSub (v : Nat) : Demonic Nat := do
  let a ← pure (v * 2)
  pure (a - a)

section

@[local distill_pure] distill_congr abs_sub (· - · : Nat → Nat → Nat)

distill_def progSubA (v : Nat) : Demonic Nat from
  ⦃(⊤ : Prop)⦄ (progSub v) ⪯[Concretization.id] progSubA ⦃(⌜· = ·⌝)⦄
  using [progSub]

end

/--
error: distill: no `@[distill_pure]` rule abstracts
  x✝³ - x✝³
-/
#guard_msgs in
distill_def progSubB (v : Nat) : Demonic Nat from
  ⦃(⊤ : Prop)⦄ (progSub v) ⪯[Concretization.id] progSubB ⦃(⌜· = ·⌝)⦄
  using [progSub]

/-! ## Priorities -/

def Flip (a x : Nat) : Prop := x = a

@[distill_pure low] distill_congr abs_succ_low Nat.succ : Flip → Eq :=
  fun _ _ h => congrArg Nat.succ h.symm

open Succ in
distill_def progLow (v : Nat) : Demonic (Nat × Nat) from
  ⦃(⊤ : Prop)⦄ (prog v) ⪯[Concretization.id] progLow ⦃(⌜· = ·⌝)⦄
  using [prog]

section

@[local distill_pure high] distill_congr abs_succ_high Nat.succ : Flip → Eq :=
  fun _ _ h => congrArg Nat.succ h.symm

/--
error: distill: no `@[distill_pure]` rule abstracts
  x✝³
-/
#guard_msgs in
open Succ in
distill_def progHigh (v : Nat) : Demonic (Nat × Nat) from
  ⦃(⊤ : Prop)⦄ (prog v) ⪯[Concretization.id] progHigh ⦃(⌜· = ·⌝)⦄
  using [prog]

end

end DistillCongrTest
