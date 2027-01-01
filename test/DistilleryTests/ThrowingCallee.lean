import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.RefSpec.Loop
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

/-! An exit relation that is an equation gives the handler of the call as well. -/

distill_def zeroA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ caller ⪯[ofStateRepr S.x] zeroA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ b _ => b = 0, estack⟨⟩)⦄
  using [caller, RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _)]

/--
info: def Distillery.CalleeTest.zeroA : StateT Nat Demonic Nat :=
do
  let r ← (calleeA 3).run
  match r with
    | Except.ok a => do
      let r ← (calleeA 4).run
      match r with
        | Except.ok a_1 => pure (a + a_1)
        | Except.error ea => pure 0
    | Except.error ea => pure 0
-/
#guard_msgs in
#print zeroA

/-! The argument `s.x` of the call depends on the state, so the spec of `callee` relates two arguments. -/

theorem callee_spec (n m : Nat) :
    ⦃fun _ => PureRefinement n m True Eq⦄ (callee n) ⪯[ofStateRepr S.x] (calleeA m)
      ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄ :=
  ⟨fun s h => by cases h.rel; exact (calleeA.synth_spec n).le_wrp s trivial⟩

noncomputable def readCaller : ExceptT Nat (StateT S Demonic) Nat := do
  let s ← get
  let x ← callee s.x
  pure (x + 1)

distill_def readCallerA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ readCaller ⪯[ofStateRepr S.x] readCallerA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [readCaller, callee_spec, RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _)]

/--
info: def Distillery.CalleeTest.readCallerA : StateT Nat Demonic Nat :=
do
  let i ← get
  let r ← (calleeA i).run
  match r with
    | Except.ok a => pure (a + 1)
    | Except.error ea => pure ea
-/
#guard_msgs in
#print readCallerA

/-! In a loop, an exception of the call leaves the loop, as an early return does. -/

noncomputable def sum (xs : List Nat) : ExceptT Nat (StateT S Demonic) Nat := do
  let mut r := 0
  for _ in xs do
    let y ← callee 3
    r := r + y
  return r

distill_def sumA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (sum xs) ⪯[ofStateRepr S.x] sumA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [sum, RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _)]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.CalleeTest.sumA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let r ←
    forIn xs (none, 0) fun x b => do
        let r ← (calleeA 3).run
        match r with
          | Except.ok a =>
            have r := b.snd + a;
            pure (ForInStep.yield (none, r))
          | Except.error ea => pure (ForInStep.done (some ea, b.snd))
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print sumA

noncomputable def sumUntil : ExceptT Nat (StateT S Demonic) Nat := do
  let mut r := 0
  repeat'
    let y ← callee 3
    r := r + y
    if 9 < r then break
  return r

distill_def sumUntilA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ sumUntil ⪯[ofStateRepr S.x] sumUntilA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [sumUntil, RefSpec.bind_exit (c₁ := callee _) (a₁ := calleeA _)]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.CalleeTest.sumUntilA : StateT Nat Demonic Nat :=
do
  let r ←
    forIn { } (none, 0) fun x b => do
        let r ← (calleeA 3).run
        match r with
          | Except.ok a =>
            have r := b.snd + a;
            if 9 < r then pure (ForInStep.done (none, r)) else pure (ForInStep.yield (none, r))
          | Except.error ea => pure (ForInStep.done (some ea, b.snd))
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print sumUntilA

end Distillery.CalleeTest
