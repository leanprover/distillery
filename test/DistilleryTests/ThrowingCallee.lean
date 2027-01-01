import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.Tactic.Distill.Congr

/-!
# A call of a program that throws under an exit layer

The concrete program `callee` throws, and its abstract program `calleeA` throws too. The callers have no
exceptions in the abstract stack. The argument
`RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _)` of `distill` relates a call to a match on the
result of `calleeA`, and `RefSpec.tail_exit` does so for a call in tail position.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)
namespace Distillery.CalleeTest
attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
structure S where (x y : Nat)

noncomputable def callee (n : Nat) : ExceptT Nat (StateT S Demonic) Nat := do
  let s ← get
  if s.x < n then throw 7
  set { s with x := s.x + 1 }
  pure s.x

noncomputable def caller : ExceptT Nat (StateT S Demonic) Nat := do
  let x ← callee 3
  let y ← callee 4
  pure (x + y)

noncomputable def tail : ExceptT Nat (StateT S Demonic) Nat := do
  let _ ← callee 3
  callee 4

distill_def calleeA (n : Nat) : ExceptT Nat (StateT Nat Demonic) Nat from
  ⦃fun _ => True⦄ (callee n) ⪯[ofStateRepr S.x] calleeA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [callee]

/--
info: def Distillery.CalleeTest.calleeA : Nat → ExceptT Nat (StateT Nat Demonic) Nat :=
fun n => do
  let i ← get
  have __do_jp : PUnit → ExceptT Nat (StateT Nat Demonic) Nat := fun x => do
    set (i + 1)
    pure i
  if i < n then throw 7 else __do_jp PUnit.unit
-/
#guard_msgs in
#print calleeA

distill_def callerA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ caller ⪯[ofStateRepr S.x] callerA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [caller, RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _)]

/--
info: def Distillery.CalleeTest.callerA : StateT Nat Demonic Nat :=
do
  let r ← (calleeA 3).run
  match r with
    | Except.ok a => do
      let r ← (calleeA 4).run
      match r with
        | Except.ok a_1 => pure (a + a_1)
        | Except.error ea => pure ea
    | Except.error ea => pure ea
-/
#guard_msgs in
#print callerA

distill_def tailA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ tail ⪯[ofStateRepr S.x] tailA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [tail, RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _), RefSpec.tail_exit (c := callee _) (a := calleeA _)]

/--
info: def Distillery.CalleeTest.tailA : StateT Nat Demonic Nat :=
do
  let r ← (calleeA 3).run
  match r with
    | Except.ok a => do
      let r ← (calleeA 4).run
      match r with
        | Except.ok a => pure a
        | Except.error ea => pure ea
    | Except.error ea => pure ea
-/
#guard_msgs in
#print tailA

end Distillery.CalleeTest
