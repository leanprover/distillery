import Demo.Zip.Regs
import Demo.Frame

/-!
# `zipWithAdd` with its frame split off

`zipWithAddFrame₀` is `zipWithAddRegs` over the split state `FState`, synthesized by `distill`, for the frame
`Fr rsp 0 0` of the return slot alone. Every access goes to `dmem` and assumes that it misses the
frame. The precondition marks `rsp` as the stack address `sp` and states the return address in the
return slot, so the return needs no guard. `zipWithAddFrame` takes `rsp` for `sp`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

synth_def zipWithAddFrame₀ (rdi rsi rdx rcx rsp sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (zipWithAddRegs₀ rdi rsi rdx rcx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))] zipWithAddFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [zipWithAddRegs₀, wrp_forIn_lockstep_bind_unit (R := _)]
  invariants
  · fun (v : BitVec 64) m (v' : BitVec 64) => v ≐ v' ∧ retAddrAt m rsp = some ra
  with finish

synth_def zipWithAddFrame (rdi rsi rdx rcx rsp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    zipWithAddFrame₀ rdi rsi rdx rcx rsp ra = zipWithAddFrame
  by sym_simp_synth kraken [zipWithAddFrame₀]

/--
info: def Distillery.Kraken.zipWithAddFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rdi rsi rdx rcx rsp ra =>
  condState (fun x => CondCode.le.cmp (rcx &&& rcx) 0#64) (throw ra) do
    let _ ←
      { }.forIn 0#64 fun x i => do
          let x ← loadIn (Fr rsp 0 0) Region.dmem 8 (rsi + i * 8#64)
          let x_1 ← loadIn (Fr rsp 0 0) Region.dmem 8 (rdi + i * 8#64)
          storeIn (Fr rsp 0 0) Region.dmem 8 (rdx + i * 8#64) (x_1 + x)
          condState (fun x => CondCode.nz.cmp rcx (i + 1#64)) (pure (ForInStep.yield (i + 1#64))) (throw ra)
    pure PUnit.unit
-/
#guard_msgs in
#print zipWithAddFrame

theorem zipWithAddFrame.refines (rdi rsi rdx rcx rsp sp : BitVec 64) (ra : Int64) :
    ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
      (zipWithAddRegs₀ rdi rsi rdx rcx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))]
      (zipWithAddFrame rdi rsi rdx rcx rsp ra)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  zipWithAddFrame.synth_spec rdi rsi rdx rcx rsp ra ▸ zipWithAddFrame₀.synth_spec rdi rsi rdx rcx rsp sp ra

#print zipWithAddFrame

end Distillery.Kraken
