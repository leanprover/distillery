import DistilleryTests.Setup.Blocks

/-!
# The instance check of a spec rule on the goal's abstract value type

The test pins the deviation "vendored unifier for spec rules" (`D10`) of `dev/vcgen-fork.md`.

The program `prog` runs `decC` and then `setC 2`. `RefSpec.bind` gives the goal of `decC` the
abstract program `?x : BlockM (BitVec 64) ?AV` and the abstract `WP` instance
`instWPOfMonadicWP … ?AV`. The rule of `wrp_decC` has the abstract value type `Bool` and the
instance `instWPOfMonadicWP … Bool`. Its unification with the goal gives the pending expression
pair `Bool =?= ?AV` and the pending instance pair of the two instances.

The unifier of `D10` instantiates the goal side of an instance pair before `isDefEqI`. Under
`distill.profile`, the counter `unify: distinct instance pair` counts the instance pairs whose two
sides are distinct terms after this instantiation. Each such pair costs a call of `Meta.isDefEq`.
The run has two such pairs. One of them is the pair of `wrp_decC`, whose goal side has the
unassigned `?AV`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.InstancePair

noncomputable def prog : BlockM CS Unit := do
  decC
  setC 2

#guard_msgs (drop info) in
set_option distill.profile true in
distill_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: unify: distinct instance pair: 2
apply Distillery.Blocks.InstancePair.prog.eq_1: 1
apply Distillery.RefSpec.bind: 1
apply Distillery.Blocks.wrp_decC: 1
apply Distillery.Blocks.wrp_setC: 1
-/
#guard_msgs in
#eval show IO Unit from do
  for (k, c) in ← Distillery.Tactic.Distill.Profile.counters do
    if k.startsWith "unify:" || k.startsWith "apply" then
      IO.println s!"{k}: {c.count}"

end Distillery.Blocks.InstancePair
