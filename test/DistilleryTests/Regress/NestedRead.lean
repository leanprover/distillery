import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.Tactic.Distill.Congr

/-!
# A program that reads the state after a nested program did

The program `caller` reads the state and calls `callee`, which reads the same state again. After the call,
the field `s.x` has three entries, with the abstract values `i`, `i'` and `i''`. Only `i` is in scope at
the abstract program `?k i` after the call.

The bug: the value solver applied the most recent entry, and the goal `i'' + 1 = ?k i` remained.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)
namespace Distillery.ScopeT
attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
structure S where (x y : Nat)
noncomputable def callee : StateT S Demonic Unit := do
  let s ← get
  let t ← get
  set { s with y := t.x }
noncomputable def caller : StateT S Demonic Nat := do
  let s ← get
  callee
  pure (s.x + 1)
distill_def callerA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ caller ⪯[ofStateRepr S.x] callerA
    ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [caller, callee]

/--
info: def Distillery.ScopeT.callerA : StateT Nat Demonic Nat :=
do
  let i ← get
  do
    let _ ← get
    let i ← get
    set i
  pure (i + 1)
-/
#guard_msgs in
#print callerA

/-! The same for the components of a pair, whose entry follows from the entry of the pair. -/

noncomputable def pairCallee : StateT (Nat × Nat) Demonic Unit := do
  let s ← get
  set (s.1, s.1)

noncomputable def pair : StateT (Nat × Nat) Demonic Nat := do
  let s ← get
  pairCallee
  pure (s.2 + 1)

@[local distill_pure] distill_congr abs_pair Prod.mk

distill_def pairA : StateT (Nat × Nat) Demonic Nat from
  ⦃fun _ => True⦄ pair ⪯[ofStateRepr fun s => s] pairA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [pair, pairCallee]

/--
info: def Distillery.ScopeT.pairA : StateT (Nat × Nat) Demonic Nat :=
do
  let i ← get
  do
    let i ← get
    set (i.fst, i.fst)
  pure (i.snd + 1)
-/
#guard_msgs in
#print pairA

end Distillery.ScopeT
