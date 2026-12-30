import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab

/-!
# The code after a loop that always exits

The loop of `prog` exits by `throw`, so its invariant states `done = false`. The abstract program
returns early, and the arm after the loop is dead code. The concrete value `()` of the arm has no
rule for an abstract value of type `Nat`, and no goal constrains the value, so the run assigns
`default`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.DeadDefault

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

noncomputable def prog (n : Nat) : ExceptT Nat (StateT CS Demonic) Unit := do
  let mut i := 0
  repeat'
    if i = n then throw i
    i := i + 1

distill_def progA (n : Nat) : StateT (BitVec 64) Demonic Nat from
  ⦃fun _ => True⦄ (prog n) ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => False; (fun i a _ => PureRefinement i a True Eq, estack⟨⟩)⦄
  using [prog]
  invariants
  · fun done c a _ => done = false ∧ PureRefinement c a True Eq
  with finish

/--
info: def Distillery.Blocks.DeadDefault.progA : Nat → StateT (BitVec 64) Demonic Nat :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x a =>
        have __do_jp := fun x =>
          have i := a.snd + 1;
          pure (ForInStep.yield (none, i));
        if a.snd = n then pure (ForInStep.done (some a.snd, a.snd)) else __do_jp PUnit.unit
  match r.fst with
    | some a => pure a
    | none => pure default
-/
#guard_msgs in
#print progA

end Distillery.Blocks.DeadDefault
