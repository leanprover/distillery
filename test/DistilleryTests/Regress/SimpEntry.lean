import Distillery.PureRefinement
import Distillery.Tactic.Distill.Command

/-!
# An entry that a precondition states after `simp`

The precondition `Rel c x` unfolds by `simp` to the entry `PureRefinement c x True Eq`. `solve`
lifts the precondition into a hypothesis `h : Rel c x` without `simp`. The value solver reads the
entries of `h` from its type in the `simp` normal form of the run, so the entry abstracts `c` to
`x`. `progA` returns `x + 1` and drops the unused parameter `c`. With the entries read from the
type as declared, `h` gives no entry, `abs_refl` abstracts `c` to itself, and `progA` returns
`c + 1`. The demo states its register entries in this way, with the precondition
`RegsRel [(.rdi, rdi), …]`.
-/

open Std.WP Lean.Order Distillery

namespace SimpEntryTest

@[distill_simp] def Rel (c x : Nat) : Prop := PureRefinement c x True Eq

@[distill_pure] theorem abs_add {a b x y : Nat} {P₁ P₂ : Prop}
    (h₁ : PureRefinement a x P₁ Eq) (h₂ : PureRefinement b y P₂ Eq) :
    PureRefinement (a + b) (x + y) (P₁ ∧ P₂) Eq := fun ⟨hp₁, hp₂⟩ => by
  rw [h₁ hp₁, h₂ hp₂]

@[distill_pure low] theorem abs_refl {c : Nat} : PureRefinement c c True Eq :=
  PureRefinement.of_rel rfl

attribute [local distill] wrp_bind Refinement.pure_rel

def prog (c : Nat) : Demonic Nat := pure (c + 1)

distill_def progA (c x : Nat) : Demonic Nat from
  ⦃(Rel c x : Prop)⦄ (prog c) ⪯[Concretization.id Prop] progA ⦃(⌜Eq · ·⌝)⦄
  using [prog]

/--
info: def SimpEntryTest.progA : Nat → Demonic Nat :=
fun x => do
  Demonic.assert True
  pure (x + 1)
-/
#guard_msgs in
#print progA

end SimpEntryTest
