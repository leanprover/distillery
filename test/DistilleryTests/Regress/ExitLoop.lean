import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.RefSpec.State

/-!
# A loop whose body exits through a concrete-only exception layer

The concrete program `prog b₀ n` runs in `BlockM CS`, and the abstract program runs in
`StateT (BitVec 64) Demonic`, which has no exception layer. The exit relation
`fun l av _ => l = .exit ∧ av = ()` relates the exit `.exit` to the abstract return value `()`.

The body of the loop exits by `throw .exit`. `RefSpec.forIn_fixLoop_exit` relates this
exit to an early return of the abstract loop, with the value `()` of the exit relation. The entry
`PureRefinement c i True Eq` relates the concrete loop value `c` to `i`, so the condition `c = n`
of the concrete body becomes `i = n`. `RefSpec.throw_exit` abstracts each `throw .exit` to a
`pure`, and the equations of the relations assign the abstract values.

The program `sum n` has the same state as its abstract program, under `ofStateRepr id`.
`RefSpec.monadLift_ExceptT_exit` abstracts its `modify (· + 1)` to a `modify` without the exit layer.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ExitLoop

attribute [local distill_pure low] PureRefinement.refl

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

noncomputable def prog (b₀ : Bool) (n : Nat) : BlockM CS Unit :=
  if b₀ then throw .exit
  else forIn FixLoop.mk 0 (fun _ c => if c = n then throw .exit else pure (ForInStep.yield (c + 1))) >>=
    fun _ => pure ()

distill_def progA (b₀ : Bool) (n : Nat) : StateT (BitVec 64) Demonic Unit from
  ⦃(⊤ : CS → Prop)⦄ (prog b₀ n) ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l av _ => l = .exit ∧ av = (), estack⟨⟩)⦄
  using [prog]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.Blocks.ExitLoop.progA : Bool → Nat → StateT (BitVec 64) Demonic Unit :=
fun b₀ n =>
  if b₀ = true then pure PUnit.unit
  else do
    let r ←
      forIn { } (none, 0) fun x a =>
          if a.snd = n then pure (ForInStep.done (some PUnit.unit, a.snd)) else pure (ForInStep.yield (none, a.snd + 1))
    match r.fst with
      | some a => pure a
      | none => pure PUnit.unit
-/
#guard_msgs in
#print progA

/-! The loop is the last statement of `tail`, so no `>>=` follows it. -/

noncomputable def tail (n : Nat) : BlockM CS Nat :=
  forIn FixLoop.mk 0 (fun _ c => if c = n then throw .exit else pure (ForInStep.done (c + 1)))

distill_def tailA (n : Nat) : StateT (BitVec 64) Demonic Nat from
  ⦃(⊤ : CS → Prop)⦄ (tail n) ⪯[ofStateRepr view] tailA
    ⦃fun c a _ => PureRefinement c a True Eq; (fun l av _ => l = .exit ∧ av = 0, estack⟨⟩)⦄
  using [tail]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.Blocks.ExitLoop.tailA : Nat → StateT (BitVec 64) Demonic Nat :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x a =>
        if a.snd = n then pure (ForInStep.done (some 0, a.snd)) else pure (ForInStep.done (none, a.snd + 1))
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print tailA

noncomputable def sum (n : Nat) : BlockM Nat Unit :=
  forIn FixLoop.mk 0 (fun _ c => do
    modify (· + 1)
    if c = n then throw .exit else pure (ForInStep.yield (c + 1))) >>= fun _ => pure ()

distill_def sumA (n : Nat) : StateT Nat Demonic Unit from
  ⦃(⊤ : Nat → Prop)⦄ (sum n) ⪯[ofStateRepr id] sumA
    ⦃fun _ _ _ => True; (fun l av _ => l = .exit ∧ av = (), estack⟨⟩)⦄
  using [sum]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.Blocks.ExitLoop.sumA : Nat → StateT Nat Demonic Unit :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x a => do
        modify fun a => a + 1
        if a.snd = n then pure (ForInStep.done (some PUnit.unit, a.snd)) else pure (ForInStep.yield (none, a.snd + 1))
  match r.fst with
    | some a => pure a
    | none => pure PUnit.unit
-/
#guard_msgs in
#print sumA

end Distillery.Blocks.ExitLoop
