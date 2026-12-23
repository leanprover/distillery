import Demo.Reverse.Regs
import Demo.Swap.Frame

/-!
# `reverse_` with its frame split off

`reverseFrame₀` is `reverseRegs` over the split state `FState`, for the frame `Fr rsp 6 0`: the
five saved registers below the return slot and the return slot of the call to `swap`. The call
becomes `callFrame` of `swapFrame₀` by the call rule `RefSpec.callRegs_callFrame`, and
`swapFrame₀.keepsFrame` proves that the call leaves the frame unchanged. `reverseFrame` takes `rsp`
for `sp` and unfolds `callFrame`: the call is the push of an unknown return address, followed by
the body of `swapFrame₀`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def reverseFrame₀ [Host] [Embeds swap] (rdi rsi rax rbx r12 r14 r15 rsp sp : BitVec 64)
    (ra : Int64) : StateT FState Demonic Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (reverseRegs rdi rsi rax rbx r12 r14 r15 rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 6 0))] reverseFrame₀
  ⦃fun _ _ _ => True; estack⟨⟩⦄
  using [reverseRegs, RefSpec.callRegs_callFrame, St.RefSpec.forIn_lockstep_bind_unit _ _ (_, _, _, _)]
  invariants
  · fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) m
      (v' : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => match v, v' with
      | (a, b, c, d), (a', b', c', d') => a ≐ a' ∧ b ≐ b' ∧ c ≐ c' ∧ d ≐ d' ∧ retAddrAt m rsp = some ra
  with finish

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
    reverseFrame₀.synth_spec rdi rsi rax rbx r12 r14 r15 rsp rsp ra

/--
info: def Distillery.Kraken.reverseFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → StateT FState Demonic Unit :=
fun rdi rsi rax rbx r12 r14 r15 rsp =>
  St.condState (fun x => CondCode.c.cmp rsi 2#64) (pure PUnit.unit) do
    St.zoom Region.frame (St.store 8 (rsp - 8#64) r15)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64) r14)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64 - 8#64) r12)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64) rbx)
    St.zoom Region.frame (St.store 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) rax)
    let _ ←
      forIn { } (rdi, rdi + rsi * 8#64 + 18446744073709551608#64, rsi - 1#64, 1#64) fun x a => do
          let _ ← pushUnknownFrame (Fr rsp 6 0) (Region.frame, rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
          let x ← St.loadIn (Fr rsp 6 0) Region.dmem 8 a.fst
          let x_1 ← St.loadIn (Fr rsp 6 0) Region.dmem 8 a.snd.fst
          St.storeIn (Fr rsp 6 0) Region.dmem 8 a.fst x_1
          St.storeIn (Fr rsp 6 0) Region.dmem 8 a.snd.fst x
          St.condState (fun x => CondCode.c.cmp a.snd.snd.snd (a.snd.snd.fst - 1#64))
              (pure
                (ForInStep.yield
                  (a.fst + 8#64, a.snd.fst + 18446744073709551608#64, a.snd.snd.fst - 1#64, a.snd.snd.snd + 1#64)))
              do
              let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64))
              let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64 - 8#64 - 8#64))
              let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64 - 8#64))
              let _ ← St.zoom Region.frame (St.load 8 (rsp - 8#64))
              pure (ForInStep.done (a.fst, a.snd.fst, a.snd.snd.fst, a.snd.snd.snd))
    pure PUnit.unit
-/
#guard_msgs in
#print reverseFrame

end Distillery.Kraken
