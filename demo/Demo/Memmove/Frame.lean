import Demo.Memmove.Regs
import Demo.Frame

/-!
# `memmove` with its frame split off

`memmoveFrame₀` is `memmoveRegs₀` over the split state `FState`, synthesized by `distill`, for the
frame `Fr rsp 0 0` of the return slot alone. Every access goes to `dmem` and assumes that it misses
the frame. The precondition marks `rsp` as the stack address `sp` and states the return address in
the return slot, so the assertion of the return holds and vanishes. `memmoveFrame` takes `rsp` for
`sp`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def memmoveFrame₀ (rdi rsi rdx rsp sp : BitVec 64) (ra : Int64) :
    StateT FState Demonic Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (memmoveRegs₀ rdi rsi rdx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))] memmoveFrame₀
  ⦃fun _ _ _ => True; estack⟨⟩⦄
  using [memmoveRegs₀, St.RefSpec.forIn_lockstep_bind_unit (R := _)]
  invariants
  · fun (v : BitVec 64) m (v' : BitVec 64) => v ≐ v' ∧ retAddrAt m rsp = some ra
  · fun (v : BitVec 64) m (v' : BitVec 64) => v ≐ v' ∧ retAddrAt m rsp = some ra
  with finish

sym_simp_def memmoveFrame (rdi rsi rdx rsp : BitVec 64) : StateT FState Demonic Unit from
    memmoveFrame₀ rdi rsi rdx rsp
  using kraken [memmoveFrame₀]

/--
info: def Distillery.Kraken.memmoveFrame : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → StateT FState Demonic Unit :=
fun rdi rsi rdx rsp =>
  St.condState (fun x => CondCode.nc.cmp rdi rsi)
    (St.condState (fun x => CondCode.z.cmp (rdx &&& rdx) 0#64) (pure PUnit.unit) do
      let _ ←
        forIn { } rdx fun x i => do
            let x ← St.loadIn (Fr rsp 0 0) Region.dmem 1 (rsi + i * 1#64 + BitVec.ofInt 64 (-1).toInt)
            St.storeIn (Fr rsp 0 0) Region.dmem 1 (rdi + i * 1#64 + BitVec.ofInt 64 (-1).toInt) x
            St.condState (fun x => !i - 1#64 == 0#64) (pure (ForInStep.yield (i - 1#64))) (pure (ForInStep.done i))
      pure PUnit.unit)
    (St.condState (fun x => CondCode.z.cmp (rdx &&& rdx) 0#64) (pure PUnit.unit) do
      let _ ←
        forIn { } 0#64 fun x i => do
            let x ← St.loadIn (Fr rsp 0 0) Region.dmem 1 (rsi + i * 1#64)
            St.storeIn (Fr rsp 0 0) Region.dmem 1 (rdi + i * 1#64) x
            St.condState (fun x => CondCode.nz.cmp rdx (i + 1#64)) (pure (ForInStep.yield (i + 1#64)))
                (pure (ForInStep.done i))
      pure PUnit.unit)
-/
#guard_msgs in
#print memmoveFrame

theorem memmoveFrame.refines (rdi rsi rdx rsp sp : BitVec 64) (ra : Int64) :
    ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
      (memmoveRegs₀ rdi rsi rdx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))]
      (memmoveFrame rdi rsi rdx rsp)
      ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  memmoveFrame.synth_spec rdi rsi rdx rsp ▸ memmoveFrame₀.synth_spec rdi rsi rdx rsp sp ra

end Distillery.Kraken
