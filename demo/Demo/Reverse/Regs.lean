import Demo.Reverse.Loops
import Demo.Swap.Regs
import Demo.RegsCall

/-!
# `reverse_` with its registers lifted

`reverseRegs₀` is `reverseLoops` over the data memory alone, synthesized by `distill`. The abstract
program runs in `StateT DataMem Demonic`, and the return of `reverse_` becomes the return of the
abstract program. The call of `swap` becomes `callRegs` of `swapRegs₀` by the call rule
`RefSpec.callA_callL`. After the call, the loop continues with the callee-saved registers `rbx`,
`r12`, `r14` and `r15` that the exit relation of `swapRegs₀` keeps.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def reverseRegs₀ [Host] [Embeds swap] (rdi rsi rax rsp rbx rbp r12 r13 r14 r15 : BitVec 64) (r₀ : BitVec 64)
    (ra : Int64) : StateT DataMem Demonic Unit from
  ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rax, rax), (.rsp, rsp), (.rbx, rbx), (.rbp, rbp), (.r12, r12), (.r13, r13),
    (.r14, r14), (.r15, r15)]⦄
  (reverseLoops r₀ ra) ⪯[ofStateRepr MachineData.dmem] reverseRegs₀
  ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8#64 ∧ v = (), estack⟨⟩)⦄
  using [reverseLoops, RefSpec.callA_callL, St.RefSpec.forIn_exit (R := _) (ab := (_, _, _, _))]
  invariants
  · fun _ t (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => match v with
      | (a14, a15, b, c) => RegsRel [(.r14, a14), (.r15, a15), (.rbx, b), (.r12, c),
          (.rsp, rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64), (.rbp, rbp), (.r13, r13)] t
  with finish

sym_simp_def reverseRegs [Host] [Embeds swap] (rdi rsi rax rbx r12 r14 r15 rsp : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic Unit from reverseRegs₀ rdi rsi rax rsp rbx r12 r14 r15 rsp ra
  using krakenStack [reverseRegs₀, swapRegs.eq_fun, BitVec.sub_add_cancel, BitVec.ofInt_int64ToInt,
    Int64.toBitVec_ofNat, Int64.toBitVec_neg, BitVec.ofNat_eq_ofNat, BitVec.add_neg_eq_sub]

/--
info: def Distillery.Kraken.reverseRegs : BitVec 64 →
  BitVec 64 →
    BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic Unit :=
fun rdi rsi rax rbx r12 r14 r15 rsp ra =>
  St.condState (fun x => CondCode.c.cmp rsi 2#64) (StateT.assert fun m => retAddrAt m rsp = some ra) do
    St.store 8 (rsp - 8#64) r15
    St.store 8 (rsp - 8#64 - 8#64) r14
    St.store 8 (rsp - 8#64 - 8#64 - 8#64) r12
    St.store 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64) rbx
    St.store 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) rax
    StateT.assert fun x => stayAt rsp (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) = true
    let _ ←
      forIn { } (rdi, rdi + rsi * 8#64 + 18446744073709551608#64, rsi - 1#64, 1#64) fun x a => do
          callRegs (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
              (swapRegs a.fst a.snd.fst (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64))
          St.condState (fun x => CondCode.c.cmp a.snd.snd.snd (a.snd.snd.fst - 1#64))
              (do
                StateT.assert fun x => stayAt rsp (rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) = true
                pure
                    (ForInStep.yield
                      (a.fst + 8#64, a.snd.fst + 18446744073709551608#64, a.snd.snd.fst - 1#64, a.snd.snd.snd + 1#64)))
              do
              let _ ← St.load 8 (rsp - 8#64 - 8#64 - 8#64 - 8#64)
              let _ ← St.load 8 (rsp - 8#64 - 8#64 - 8#64)
              let _ ← St.load 8 (rsp - 8#64 - 8#64)
              let _ ← St.load 8 (rsp - 8#64)
              StateT.assert fun m => retAddrAt m rsp = some ra
              pure (ForInStep.done (a.fst, a.snd.fst, a.snd.snd.fst, a.snd.snd.snd))
    pure PUnit.unit
-/
#guard_msgs in
#print reverseRegs

theorem reverseRegs.refines [Host] [Embeds swap] (rdi rsi rax rbx rbp r12 r13 r14 r15 rsp : BitVec 64)
    (ra : Int64) :
    ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rax, rax), (.rsp, rsp), (.rbx, rbx), (.rbp, rbp), (.r12, r12), (.r13, r13),
      (.r14, r14), (.r15, r15)]⦄
      (reverseLoops rsp ra) ⪯[ofStateRepr MachineData.dmem]
      (reverseRegs rdi rsi rax rbx r12 r14 r15 rsp ra)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = rsp + 8#64 ∧ v = (), estack⟨⟩)⦄ :=
  reverseRegs.synth_spec rdi rsi rax rbx r12 r14 r15 rsp ra ▸
    reverseRegs₀.synth_spec rdi rsi rax rsp rbx rbp r12 r13 r14 r15 rsp ra

end Distillery.Kraken
