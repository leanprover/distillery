import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop

/-!
# An invariant of the concretization

`(ofStateRepr view).withInv fun s => s.zf = false` relates only states whose flag is clear. The
concrete step `needClear` has undefined behaviour if the flag is set, and it refines `pure ()`. The
specs of the steps hold under `ofStateRepr view`, and `RefSpec.withInv` lifts them after `open scoped Distillery.WithInv`. No program below
has a loop invariant for the flag.

* `progA` has an exception layer in both programs, with a jump out of the loop.
* `exitA` has an exit layer, and its loop exits by `throw .exit`.
* The step `decC` changes the flag. `distill` leaves the condition that the step keeps the
  invariant.
* The return relation of `pure ()`, the exception relation of `throw .exit` and the return relation
  of a loop follow from the invariant.
* The assertions of the step `bump` have two state arguments.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)
open scoped Distillery.WithInv

namespace Distillery.Blocks.WithInv

noncomputable def needClear : BlockM CS Unit := modifyIf (fun s => s.zf = false) id

@[local distill] theorem RefSpec.needClear {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => s.zf = false ∧ Q () () s⦄
      WithInv.needClear ⪯[ofStateRepr view] (pure () : BlockM (BitVec 64) Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_pure_eq] at hs
  simp only [WithInv.needClear, wp_modifyIf]
  rw [Concretization.post_pi]
  exact ⟨hs.1.1, (), hs.1.2, hs.2⟩

@[local distill] theorem RefSpec.needClear_exit {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Unit → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => s.zf = false ∧ Q () () s⦄
      WithInv.needClear ⪯[ofStateRepr view] (pure () : StateT (BitVec 64) Demonic Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_pure_eq] at hs
  simp only [WithInv.needClear, wp_modifyIf]
  rw [Concretization.post_pi]
  exact ⟨hs.1.1, (), hs.1.2, hs.2⟩

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)
@[local distill_pure] distill_congr abs_beq (· == · : BitVec 64 → BitVec 64 → Bool)
@[local distill_pure] distill_congr abs_add (· + · : BitVec 64 → BitVec 64 → BitVec 64)

def jmpIf (b : Bool) (l : Nat) : BlockM CS Unit := branch (fun _ => b) (.lbl l)

@[local distill] theorem RefSpec.jmpIf (b b' : Bool) (l : Nat) {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => PureRefinement b b' True Eq ∧ (b' = true → E.1 (.lbl l) (.lbl l) s) ∧
      (b' = false → Q () () s)⦄
      (WithInv.jmpIf b l) ⪯[ofStateRepr view] (branch (fun _ => b') (.lbl l) : BlockM (BitVec 64) Unit)
      ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_branch] at hs
  obtain ⟨⟨hb, hjmp, hfall⟩, hw⟩ := hs
  obtain rfl := hb trivial
  simp only [WithInv.jmpIf, wp_branch]
  cases b
  · rw [Concretization.post_pi]
    exact ⟨(), hfall rfl, hw⟩
  · show (ofStateRepr view).post E.1 Ea.1 (.lbl l) s
    rw [Concretization.post_pi]
    exact ⟨.lbl l, hjmp rfl, hw⟩

noncomputable def prog (n : BitVec 64) : BlockM CS Unit := do
  let _ ← forIn FixLoop.mk (0 : BitVec 64) fun _ c => do
    needClear
    setC 7
    jmpIf (c == n) 3
    pure (ForInStep.yield (c + 1))
  needClear

distill_def progA (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (prog n) ⪯[ofStateRepr view |>.withInv fun s => s.zf = false] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog] with finish

/--
info: def Distillery.Blocks.WithInv.progA : BitVec 64 → BlockM (BitVec 64) Unit :=
fun n => do
  let _ ←
    forIn { } 0 fun x a => do
        pure PUnit.unit
        modifyIf (fun x => True) fun x => 7
        branch (fun x => a == n) (Lbl.lbl 3)
        pure (ForInStep.yield (a + 1))
  pure PUnit.unit
-/
#guard_msgs in
#print progA

noncomputable def exit (n : BitVec 64) : BlockM CS Unit := do
  let _ ← forIn FixLoop.mk (0 : BitVec 64) fun _ c => do
    needClear
    if c = n then throw .exit else pure (ForInStep.yield (c + 1))
  pure ()

distill_def exitA (n : BitVec 64) : StateT (BitVec 64) Demonic Unit from
  ⦃fun _ => True⦄ (exit n) ⪯[ofStateRepr view |>.withInv fun s => s.zf = false] exitA
    ⦃fun _ _ _ => True; (fun l av _ => l = .exit ∧ av = (), estack⟨⟩)⦄
  using [exit] with finish

/--
info: def Distillery.Blocks.WithInv.exitA : BitVec 64 → StateT (BitVec 64) Demonic Unit :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x r => do
        pure PUnit.unit
        if r.snd = n then pure (ForInStep.done (some PUnit.unit, r.snd)) else pure (ForInStep.yield (none, r.snd + 1))
  match r.fst with
    | some a => fun a_1 => pure a a_1
    | none => pure PUnit.unit
-/
#guard_msgs in
#print exitA

example : ⦃fun s => s.r = 5⦄ decC ⪯[ofStateRepr view |>.withInv fun s => s.zf = false]
    (do
      let z ← peek fun (a : BitVec 64) => a - 1 == 0
      modifyIf (fun _ => True) (· - 1)
      pure z : BlockM (BitVec 64) Bool)
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill
  rename_i s _ _ _ _
  guard_target =ₛ (s.r - 1 == 0) = false
  simp [*]

example : ⦃fun _ => True⦄ (pure () : BlockM CS Unit) ⪯[ofStateRepr view |>.withInv fun s => s.zf = false]
    (pure () : BlockM (BitVec 64) Unit)
    ⦃fun _ _ s => s.zf = false; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill with finish

example : ⦃fun _ => True⦄ (throw .exit : BlockM CS Unit)
    ⪯[ofStateRepr view |>.withInv fun s => s.zf = false] (throw .exit : BlockM (BitVec 64) Unit)
    ⦃fun _ _ _ => True; (fun l l' s => l = l' ∧ s.zf = false, estack⟨⟩)⦄ := by
  distill with finish

noncomputable def loop (n : BitVec 64) : BlockM CS Unit := do
  let _ ← forIn FixLoop.mk (0 : BitVec 64) fun _ c => do
    setC 7
    if c = n then pure (ForInStep.done c) else pure (ForInStep.yield (c + 1))
  pure ()

distill_def loopA (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (loop n) ⪯[ofStateRepr view |>.withInv fun s => s.zf = false] loopA
    ⦃fun _ _ s => s.zf = false; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [loop] with finish

def bump : StateT Nat (StateT Bool Demonic) Unit := fun n => pure ((), n + 1)

@[local distill] theorem RefSpec.bump {Q : Unit → Unit → Nat → Bool → Prop} {E : EStack⟨⟩} :
    ⦃fun n => Q () () (n + 1)⦄ WithInv.bump ⪯[ofStateRepr id] WithInv.bump ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea n b h => ?_⟩
  rw [meet_apply, meet_apply, meet_prop_eq_and] at h
  simp only [ofStateRepr_pred, id, WithInv.bump, StateT.wp_apply_eq, StateT.run,
    MonadicWP.wp_pure_eq] at h ⊢
  simp only [Concretization.post, iSup_apply, iSup_prop_eq_exists, meet_apply, meet_prop_eq_and]
  exact ⟨(), h⟩

example : ⦃fun _ _ => True⦄ bump
    ⪯[(ofStateRepr id : Concretization (Nat → Bool → Prop) (Nat → Bool → Prop)).withInv fun _ b => b = false]
    bump ⦃fun _ _ _ b => b = false; estack⟨⟩⦄ := by
  distill with finish

end Distillery.Blocks.WithInv
