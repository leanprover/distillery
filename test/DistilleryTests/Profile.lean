import DistilleryTests.Setup.Blocks

/-!
# The counters of `distill.profile`

The program `prog` runs two register writes `setC`. With `set_option distill.profile true`, the run
of `distill` counts its steps. The counts are deterministic, the times and the instructions are
not, so the test prints the counts only. The run builds three rules, for the equation `prog.eq_1`,
for `RefSpec.bind` and for `wrp_setC`. It applies the first two once each and `wrp_setC` twice.

The test pins the deviation "counters" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ProfileTest

noncomputable def prog : BlockM CS Unit := do
  setC 1
  setC 2

#guard_msgs (drop info) in
set_option distill.profile true in
distill_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: solve wrp: 8
rule construction: schematic synthInstance: 4
rule construction: schematic: 3
rule construction: instantiate: 3
rule construction: unify: 3
rule construction: synthAppInstances: 3
rule construction: proof: 3
rule construction: pattern: 3
rule construction: 3
fill hole: 4
unify: distinct instance pair: 1
apply Distillery.Blocks.ProfileTest.prog.eq_1: 1
restore hole scope: 4
apply Distillery.RefSpec.bind: 1
apply Distillery.Blocks.wrp_setC: 2
dead-code check: 1
-/
#guard_msgs in
#eval show IO Unit from do
  for (k, c) in ← Distillery.Tactic.Distill.Profile.counters do
    IO.println s!"{k}: {c.count}"

end Distillery.Blocks.ProfileTest
