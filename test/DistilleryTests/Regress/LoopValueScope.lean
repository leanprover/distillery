import DistilleryTests.Setup.Blocks
import Distillery.Refinement.Lockstep

/-!
# A condition on the concrete loop value after a step of the body

The concrete loop of `prog n` and the abstract loop have separate loop values, `i` and `a`, with the
entry `PureRefinement i a True Eq`. The body writes the register and then tests `i = n`. The
abstract body tests `a = n`.

The bug: `RefSpec.bind` filled the hole `?fa a` of the abstract body by the delayed assignment
`?fa a := ?b`, and the holes of `?b` kept the context of the goal, which holds `i`. So `i` was in
the context of the hole of the `if`, the run did not abstract the condition `i = n`, and the
abstract program mentioned `i`. Now the holes that a rule leaves in `?b` take the context of `?fa`
extended by `a`. The test pins the deviation "synthesis holes in their context" of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.LoopValueScope

@[local distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq :=
  fun _ => rfl

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

noncomputable def prog (n : Nat) : BlockM CS Nat :=
  FixLoop.mk.forIn 0 fun _ i => do
    setC 7
    if i = n then pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))

distill_def progA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (prog n) ⪯[ofStateRepr view] progA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog, RefSpec.ofStateRepr.forIn_fixLoop_ExceptT
    (fun (c : Nat) (_ : CS) (a : Nat) => PureRefinement c a True Eq) 0 0]

/--
info: def Distillery.Blocks.LoopValueScope.progA : Nat → BlockM (BitVec 64) Nat :=
fun n =>
  { }.forIn 0 fun x a => do
    modifyIf (fun x => True) fun x => 7
    if a = n then pure (ForInStep.done a) else pure (ForInStep.yield (a + 1))
-/
#guard_msgs in
#print progA

end Distillery.Blocks.LoopValueScope
