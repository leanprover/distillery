import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab

/-!
# One loop spec for every program monad and concretization

The invariant `fun done c a s => …` of `RefSpec.forIn_fixLoop` relates the loop values `c` and `a` and
states facts about the state `s`. Its case `done = true` holds at the exit of the loop. The pattern
`(j, u)` of an invariant names the variables of the abstract loop. A loop without an invariant is an
error that names the missing entry of the `invariants` section.

The monads have no state (`countDA`), one state (`countIdA`, `countCompA`) and two states (`count2A`).
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.LoopInvariantTest

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_pair Prod.mk

noncomputable def sum (n : Nat) : BlockM CS Nat :=
  forIn FixLoop.mk (0, 0) (fun _ (p : Nat × Nat) =>
    if p.1 = n then pure (.done p)
    else setC 7 >>= fun _ => pure (.yield (p.1 + 1, p.2 + p.1))) >>= fun p => pure p.2

distill_def sumA (n : Nat) : BlockM (BitVec 64) Nat from
  ⦃(⊤ : CS → Prop)⦄ (sum n) ⪯[ofStateRepr view] sumA
    ⦃fun c a _ => PureRefinement c a True Eq ∧ a = a + (n - n); (fun l l' _ => l = l', estack⟨⟩)⦄
  using [sum]
  invariants
  · fun done c ((j, u) : Nat × Nat) _ =>
      PureRefinement c (j, u) True Eq ∧ j ≤ n ∧ (done = true → j = n)
  with finish

/--
info: def Distillery.LoopInvariantTest.sumA : Nat → BlockM (BitVec 64) Nat :=
fun n => do
  let mut j := 0
  let mut u := 0
  repeat'
    if j = n then 
      break
    else
      modifyIf (fun x => True) fun x => 7
      u := u + j
      j := j + 1
  pure u
-/
#guard_msgs in
#print sumA

section

@[local distill_pure low] theorem abs_nat {c : Nat} : PureRefinement c c True Eq := fun _ => rfl

noncomputable def count {m : Type → Type} [Monad m] [MonadTail m] (n : Nat) : m Nat :=
  forIn FixLoop.mk 0 fun _ i => if i < n then pure (.yield (i + 1)) else pure (.done i)

distill_def countDA (n : Nat) : Demonic Nat from
  ⦃True⦄ (count n : Demonic Nat) ⪯[Concretization.id] countDA ⦃fun a b => PureRefinement a b True Eq⦄
  using [count]
  invariants
  · fun _ c a => PureRefinement c a True Eq

distill_def countIdA (n : Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (count n : StateT Nat Demonic Nat) ⪯[Concretization.id] countIdA
    ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [count]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

distill_def countCompA (n : Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (count n : StateT Nat Demonic Nat) ⪯[(ofStateRepr id).comp (ofStateRepr id)] countCompA
    ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [count]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
error: distill: the `invariants` section has no invariant `inv1` of type
  LockstepInvariant Nat Nat (Nat → Prop)
-/
#guard_msgs in
distill_def noInvA (n : Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (count n : StateT Nat Demonic Nat) ⪯[Concretization.id] noInvA
    ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [count]

distill_def count2A (n : Nat) : StateT Nat (StateT Bool Demonic) Nat from
  ⦃fun _ _ => True⦄ (count n : StateT Nat (StateT Bool Demonic) Nat) ⪯[ofStateRepr id] count2A
    ⦃fun a b _ _ => PureRefinement a b True Eq ∧ b = n⦄
  using [count]
  invariants
  · fun done c a _ _ => PureRefinement c a True Eq ∧ a ≤ n ∧ (done = true → a = n)
  with finish

/--
info: def Distillery.LoopInvariantTest.count2A : Nat → StateT Nat (StateT Bool Demonic) Nat :=
fun n => do
  let mut a := 0
  while' a < n do
    a := a + 1
  pure a
-/
#guard_msgs in
#print count2A

end

end Distillery.LoopInvariantTest
