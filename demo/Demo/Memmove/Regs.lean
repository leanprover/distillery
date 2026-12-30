import Demo.Regs
import Demo.Memmove.Loops

/-!
# `memmove` with its registers lifted

`memmoveRegs₀` is `memmoveLoops` over the data memory alone, synthesized by `distill`, and
`memmoveRegs` is `memmoveRegs₀` with its branch conditions stated as comparisons of the values. The
abstract program runs in `StateT DataMem Demonic`, so the return of `memmove` becomes the return of
the abstract program: the exit relation relates the exit at `ra` with `rax` holding `dst` and the
stack pointer of the caller to the return of `()`. The lifting relation `RegsRel` names the
registers that become values: `rdi`, `rsi`, `rdx` and `rsp` are parameters, and each loop has one
value `i`. The backward loop holds `i` in both `rcx` and `rdx`, the forward loop holds `i` in `rcx`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def memmoveRegs₀ (rdi rsi rdx rsp : BitVec 64) (r₀ : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic Unit from
  ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rsp, rsp)]⦄
  (memmoveLoops r₀ ra) ⪯[ofStateRepr MachineData.dmem] memmoveRegs₀
  ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rax = rdi ∧ t.regs.get64 .rsp = r₀ + 8 ∧ v = (),
    estack⟨⟩)⦄
  using [memmoveLoops, condState]
  invariants
  · fun done _ (i : BitVec 64) t => done = false ∧ RegsRel [(.rsi, rsi), (.rax, rdi), (.rsp, rsp), (.rcx, i), (.rdx, i)] t
  · fun done _ (i : BitVec 64) t => done = false ∧ RegsRel [(.rsi, rsi), (.rax, rdi), (.rsp, rsp), (.rcx, i), (.rdx, rdx)] t
  with finish

sym_simp_def memmoveRegs (rdi rsi rdx : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic Unit from memmoveRegs₀ rdi rsi rdx rsp rsp ra
  using kraken [memmoveRegs₀, CondCode.cmp_nz_eq_true, CondCode.cmp_z_eq_true,
    CondCode.cmp_nc_eq_true, BitVec.and_self, BitVec.mul_one, Bool.not_eq_true', beq_eq_true_eq,
    beq_eq_false_iff_ne, add_ofInt_neg_one, BitVec.sub_self, BitVec.toInt_zero, BitVec.reduceSLT,
    Bool.not_false]

theorem memmoveRegs.refines (rdi rsi rdx : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rsp, rsp)]⦄
      (memmoveLoops rsp ra) ⪯[ofStateRepr MachineData.dmem] (memmoveRegs rdi rsi rdx rsp ra)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rax = rdi ∧ t.regs.get64 .rsp = rsp + 8 ∧
        v = (), estack⟨⟩)⦄ :=
  memmoveRegs.synth_spec rdi rsi rdx rsp ra ▸ memmoveRegs₀.synth_spec rdi rsi rdx rsp rsp ra

/--
info: def Distillery.Kraken.memmoveRegs : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic Unit :=
fun rdi rsi rdx rsp ra =>
  if rsi ≤ rdi then
    if rdx = 0#64 then StateT.assert fun m => retAddrAt m rsp = some ra
    else do
      let mut i := rdx
      repeat'
        let x ← St.load 1 (rsi + i - 1#64)
        St.store 1 (rdi + i - 1#64) x
        if ¬i - 1#64 = 0#64 then 
          i := i - 1#64
        else
          StateT.assert fun m => retAddrAt m rsp = some ra
          return
  else
    if rdx = 0#64 then StateT.assert fun m => retAddrAt m rsp = some ra
    else do
      let mut i := 0#64
      repeat'
        let x ← St.load 1 (rsi + i)
        St.store 1 (rdi + i) x
        if ¬rdx = i + 1#64 then 
          i := i + 1#64
        else
          StateT.assert fun m => retAddrAt m rsp = some ra
          return
-/
#guard_msgs in
#print memmoveRegs

end Distillery.Kraken
