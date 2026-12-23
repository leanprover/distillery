import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.RefSpec.State

/-!
# A loop whose body exits through a concrete-only exception layer

The concrete program `prog b₀ n` runs in `BlockM CS`, and the abstract program runs in
`StateT (BitVec 64) Demonic`, which has no exception layer. The exit relation
`fun l av _ => l = .exit ∧ av = ()` relates the exit `.exit` to the abstract return value `()`.

The body of the loop exits by `throw .exit`. `RefSpec.forIn_fixLoop_exit_earlyReturn` relates this
exit to an early return of the abstract loop, with the value `()` of the exit relation. The entry
`PureRefinement c i True Eq` relates the concrete loop value `c` to `i`, so the condition `c = n`
of the concrete body becomes `i = n`. `RefSpec.throw_exit` abstracts each `throw .exit` to a
`pure`, and the equations of the relations assign the abstract values.

The program `sum n` has the same state as its abstract program, under `ofStateRepr id`.
`RefSpec.ofStateRepr.modify_exit` abstracts its `modify (· + 1)` to the same `modify`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ExitLoop

@[local distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq :=
  fun _ => rfl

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

/--
info: def Distillery.Blocks.ExitLoop.progA : Bool → Nat → StateT (BitVec 64) Demonic Unit :=
fun b₀ n =>
  if b₀ = true then pure PUnit.unit
  else do
    let r ←
      forIn { } (none, 0) fun x r =>
          if r.snd = n then pure (ForInStep.done (some PUnit.unit, r.snd)) else pure (ForInStep.yield (none, r.snd + 1))
    match r.fst with
      | some a => fun a_1 => pure a a_1
      | none => pure PUnit.unit
-/
#guard_msgs in
#print progA

noncomputable def sum (n : Nat) : BlockM Nat Unit :=
  forIn FixLoop.mk 0 (fun _ c => do
    modify (· + 1)
    if c = n then throw .exit else pure (ForInStep.yield (c + 1))) >>= fun _ => pure ()

distill_def sumA (n : Nat) : StateT Nat Demonic Unit from
  ⦃(⊤ : Nat → Prop)⦄ (sum n) ⪯[ofStateRepr id] sumA
    ⦃fun _ _ _ => True; (fun l av _ => l = .exit ∧ av = (), estack⟨⟩)⦄
  using [sum]

/--
info: def Distillery.Blocks.ExitLoop.sumA : Nat → StateT Nat Demonic Unit :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x r => do
        modify fun x => x + 1
        if r.snd = n then pure (ForInStep.done (some PUnit.unit, r.snd)) else pure (ForInStep.yield (none, r.snd + 1))
  match r.fst with
    | some a => fun a_1 => pure a a_1
    | none => pure PUnit.unit
-/
#guard_msgs in
#print sumA

end Distillery.Blocks.ExitLoop
