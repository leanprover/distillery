import Demo.Regs
import Demo.Swap.Loops

/-!
# `swap` with its registers lifted

`swapRegs₀` is `swapLoops` over the data memory alone, synthesized by `distill`. The abstract
program runs in `StateT DataMem Demonic`, so the return of `swap` becomes the return of the
abstract program. `rdi`, `rsi` and `rsp` are parameters. The callee-saved registers of the SysV
calling convention, `rbx`, `rbp` and `r12` to `r15`, are parameters too, and the exit relation
states that the return leaves them unchanged. The return relation is `False`: `swapLoops` leaves
only through its exit, and the call rule `RefSpec.callA_callL` needs this relation of the callee.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def swapRegs₀ (rdi rsi rsp rbx rbp r12 r13 r14 r15 : BitVec 64) (r₀ : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic Unit from
  ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rsp, rsp), (.rbx, rbx), (.rbp, rbp), (.r12, r12), (.r13, r13),
    (.r14, r14), (.r15, r15)]⦄
  (swapLoops r₀ ra) ⪯[ofStateRepr MachineData.dmem] swapRegs₀
  ⦃fun _ _ _ => False; (fun l v t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧ RegsRel [(.rbx, rbx), (.rbp, rbp),
    (.r12, r12), (.r13, r13), (.r14, r14), (.r15, r15)] t ∧ v = (), estack⟨⟩)⦄
  using [swapLoops]
  with finish

sym_simp_def swapRegs (rdi rsi : BitVec 64) (rsp : BitVec 64) (ra : Int64) : StateT DataMem Demonic Unit from
    swapRegs₀ rdi rsi rsp rsp ra
  using kraken [swapRegs₀]

theorem swapRegs.eq_fun (rdi rsi rsp : BitVec 64) : swapRegs₀ rdi rsi rsp rsp = swapRegs rdi rsi rsp :=
  funext (swapRegs.synth_spec rdi rsi rsp)


theorem swapRegs.refines (rdi rsi rbx rbp r12 r13 r14 r15 : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rsp, rsp), (.rbx, rbx), (.rbp, rbp), (.r12, r12), (.r13, r13),
      (.r14, r14), (.r15, r15)]⦄
      (swapLoops rsp ra) ⪯[ofStateRepr MachineData.dmem] (swapRegs rdi rsi rsp ra)
      ⦃fun _ _ _ => False; (fun l v t => l = ra ∧ t.regs.get64 .rsp = rsp + 8 ∧ RegsRel [(.rbx, rbx), (.rbp, rbp),
        (.r12, r12), (.r13, r13), (.r14, r14), (.r15, r15)] t ∧ v = (), estack⟨⟩)⦄ :=
  swapRegs.synth_spec rdi rsi rsp ra ▸ swapRegs₀.synth_spec rdi rsi rsp rbx rbp r12 r13 r14 r15 rsp ra

/--
info: def Distillery.Kraken.swapRegs : BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic Unit :=
fun rdi rsi rsp ra => do
  let x ← St.load 8 rdi
  let x_1 ← St.load 8 rsi
  St.store 8 rdi x_1
  St.store 8 rsi x
  StateT.assert fun m => retAddrAt m rsp = some ra
-/
#guard_msgs in
#print swapRegs

end Distillery.Kraken
