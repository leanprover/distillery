import DistilleryTests.Setup.Blocks
import Distillery.Tactic.Distill.WRPApp

/-!
# The abstract `WP` instance of a rule spells the orders of the goal

`WRPApp.schematic` replaces the abstract side of a goal `pre ⊑ wrp γ c a Q E` by metavariables. Its
abstract `WP` instance is `instWPOfMonadicWP m APred AEPosts po epo inst ?α`. A rule built from it
contains this instance, and every application of the rule matches it against the abstract `WP`
instance of the goal.

The goal below spells its abstract `WP` instance as `instWPOfMonadicWP`, as the premises of
`RefSpec.bind` do. The orders of this instance are `CompleteLattice.toPartialOrder l`, where `l` is a
complete lattice argument of `wrp`. The test checks that `schematic` uses the same
orders: with `?α` assigned to the abstract value type, the instance of the rule is the instance of
the goal.

The bug: `schematic` synthesized the orders and got `instOrderPi`. This order is defeq to the order
of the goal only after `CompleteLattice.toPartialOrder` unfolds, and the matcher unfolded it at each
rule application. The `solve` phase of the bench families `Loop` and `PurePrecond` took 20 % more
instructions.
-/

open Lean Meta Elab Term Std.WP Lean.Order Distillery Distillery.Blocks Distillery.Tactic.Distill
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.SchematicOrder

/-- info: true -/
#guard_msgs in
#eval show TermElabM Bool from do
  let stx ← `(∀ (a : BlockM (BitVec 64) Unit) (Q : Unit → Unit → CS → Prop)
      (E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩),
      ⊤ ⊑ wrp (instA := instWPOfMonadicWP) (ofStateRepr view) (setC 7) a Q E)
  let ty ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  forallTelescope ty fun _ body => do
    let_expr PartialOrder.rel _ _ _ rhs := body | return false
    let some info := isWRPApp? rhs | return false
    let schem ← info.schematic
    unless ← isDefEq schem.AValue info.AValue do return false
    return (← instantiateMVars schem.args[14]!) == info.args[14]!

end Distillery.Blocks.SchematicOrder
