import Demo.Reverse.Regs
import Demo.Swap.Frame

/-!
# `reverse_` with its frame split off

`reverseFrame₀` is `reverseRegs` over the split state `FState`, for the frame `Fr rsp 6 0`: the
five saved registers below the return slot and the return slot of the call to `swap`. The call
becomes `callFrame` of `swapFrame₀` by the call rule `RefSpec.callRegs_callFrame`, and
`swapFrame₀.keepsFrame` proves that the call leaves the frame unchanged. The concretization has the
invariant that the return slot of `reverse_` holds the return address. `reverseFrame` takes `rsp`
for `sp` and unfolds `callFrame`: the call is the push of an unknown return address, followed by
the body of `swapFrame₀`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Distillery.WithInv

namespace Distillery.Kraken

distill_def reverseFrame₀ [Host] [Embeds swap] (rdi rsi rax rbx r12 r14 r15 rsp sp : BitVec 64)
    (ra : Int64) : StateT FState Demonic Unit from
  ⦃fun _ => rsp ≐ₛ sp⦄
  (reverseRegs rdi rsi rax rbx r12 r14 r15 rsp ra)
    ⪯[ofStateRepr (FState.split (Fr rsp 6 0)) |>.withInv fun m => retAddrAt m rsp = some ra] reverseFrame₀
  ⦃fun _ _ _ => True; estack⟨⟩⦄
  using [reverseRegs, RefSpec.callRegs_callFrame] with finish

sym_simp_def reverseFrame [Host] [Embeds swap] (rdi rsi rax rbx r12 r14 r15 rsp : BitVec 64) :
    StateT FState Demonic Unit from reverseFrame₀ rdi rsi rax rbx r12 r14 r15 rsp rsp
  using kraken [reverseFrame₀, swapFrame₀, callFrame, bind_assoc]

theorem reverseFrame.refines [Host] [FunDecls] [Embeds swap]
    (rdi rsi rax rbx r12 r14 r15 rsp : BitVec 64) (ra : Int64) :
    ⦃fun m => rsp ≐ₛ rsp ∧ retAddrAt m rsp = some ra⦄
      (reverseRegs rdi rsi rax rbx r12 r14 r15 rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 6 0))]
      (reverseFrame rdi rsi rax rbx r12 r14 r15 rsp)
      ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  reverseFrame.synth_spec rdi rsi rax rbx r12 r14 r15 rsp ▸
    Refinement.of_withInv (reverseFrame₀.synth_spec rdi rsi rax rbx r12 r14 r15 rsp rsp ra)

/--
info: def Distillery.Kraken.reverseFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → StateT FState Demonic Unit :=
fun rdi rsi rax rbx r12 r14 r15 rsp =>
  if CondCode.c.cmp rsi 2#64 = true then pure PUnit.unit
  else do
    St.zoom Region.frame (St.store 8 (rsp - 8#64) r15)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64) r14)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64 - 8#64) r12)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64) rbx)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) rax)
    let _ ←
      do
        let mut p := rdi
        let mut q := rdi + rsi * 8#64 + 18446744073709551608#64
        let mut k := rsi - 1#64
        let mut i := 1#64
        repeat'
          let _ ← pushUnknownFrame (Fr rsp 6 0) (Region.frame, rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
          let x ← St.loadIn (Fr rsp 6 0) Region.dmem 8 p
          let x_1 ← St.loadIn (Fr rsp 6 0) Region.dmem 8 q
          St.storeIn (Fr rsp 6 0) Region.dmem 8 p x_1
          St.storeIn (Fr rsp 6 0) Region.dmem 8 q x
          if CondCode.c.cmp i (k - 1#64) = true then 
            p := p + 8#64
            q := q + 18446744073709551608#64
            k := k - 1#64
            i := i + 1#64
          else
            let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64))
            let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64 - 8#64 - 8#64))
            let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64 - 8#64))
            let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64))
            break
        pure (p, q, k, i)
    pure PUnit.unit
-/
#guard_msgs in
#print reverseFrame

end Distillery.Kraken
