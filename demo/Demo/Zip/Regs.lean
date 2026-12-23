import Demo.Regs

/-!
# `zipWithAdd` with its registers lifted

`zipWithAddRegs₀` is `zipWithAddLoops` over the data memory alone, synthesized by `distill`, and
`zipWithAddRegs` is `zipWithAddRegs₀` with its branch conditions stated as comparisons of the values.
The abstract program runs in `StateT DataMem Demonic`, so the return of `zipWithAdd` becomes the
return of the abstract program: the exit relation `fun l v t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧ v = ()`
relates the exit at `ra` with the stack pointer of the caller to the return of `()`. The exit inside
the loop stops the abstract loop. The lifting relation `RegsRel` names the registers that become
values: `rdi`, `rsi`, `rdx`, `rcx` and `rsp` are parameters, and `rax` is the value of the loop.
`zipWithAddRegs` takes the stack pointer of the entry state `r₀ ra` for `rsp`, so the stack tests of
the jumps hold and vanish. The run binds the loaded values of `r8` as variables and keeps the guards
of the instruction layer: a load and a store need a mapped cell, and the return needs the return
address of `r₀ ra` in the return slot.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def zipWithAddRegs₀ (rdi rsi rdx rcx rsp : BitVec 64) (r₀ : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic Unit from
  ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rcx, rcx), (.rsp, rsp)]⦄
  (zipWithAddLoops r₀ ra) ⪯[ofStateRepr MachineData.dmem] zipWithAddRegs₀
  ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧ v = (), estack⟨⟩)⦄
  using [zipWithAddLoops, St.RefSpec.forIn_exit (R := _)]
  invariants
  · fun _ t rax => RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rcx, rcx), (.rsp, rsp),
      (.rax, rax)] t

sym_simp_def zipWithAddRegs (rdi rsi rdx rcx : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic Unit from
    zipWithAddRegs₀ rdi rsi rdx rcx rsp rsp ra
  using kraken [zipWithAddRegs₀, St.condState_const, CondCode.cmp_nz_eq_true, CondCode.cmp_le_eq_true,
    BitVec.and_self, BitVec.toInt_zero, BitVec.sub_self, BitVec.reduceSLT, Bool.not_false]

theorem zipWithAddRegs.refines (rdi rsi rdx rcx : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rcx, rcx), (.rsp, rsp)]⦄
      (zipWithAddLoops rsp ra) ⪯[ofStateRepr MachineData.dmem] (zipWithAddRegs rdi rsi rdx rcx rsp ra)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = rsp + 8 ∧ v = (), estack⟨⟩)⦄ :=
  zipWithAddRegs.synth_spec rdi rsi rdx rcx rsp ra ▸ zipWithAddRegs₀.synth_spec rdi rsi rdx rcx rsp rsp ra

/--
info: def Distillery.Kraken.zipWithAddRegs : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic Unit :=
fun rdi rsi rdx rcx rsp ra =>
  if rcx.toInt ≤ 0 then StateT.assert fun m => retAddrAt m rsp = some ra
  else do
    let mut i := 0#64
    repeat'
      let x ← St.load 8 (rsi + i * 8#64)
      let x_1 ← St.load 8 (rdi + i * 8#64)
      St.store 8 (rdx + i * 8#64) (x_1 + x)
      if ¬rcx = i + 1#64 then 
        i := i + 1#64
      else
        StateT.assert fun m => retAddrAt m rsp = some ra
        break
-/
#guard_msgs in
#print zipWithAddRegs

end Distillery.Kraken
