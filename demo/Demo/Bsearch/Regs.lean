import Demo.Regs
import Demo.Bsearch.Loops

/-!
# The binary search with its registers lifted

`bsearchRegs₀` is `bsearchLoops` over the data memory alone, synthesized by `distill`, and
`bsearchRegs` is `bsearchRegs₀` with its branch conditions stated as comparisons of the values. The
abstract program runs in `StateT DataMem Demonic`, so the return of `bsearch` becomes the return of
the abstract program: the exit relation relates the exit at `ra` with the stack pointer of the caller
to the return of the value of `rax`. The lifting relation `RegsRel` names the registers that become
values: `rdi` (the array), `rdx` (the key) and `rsp` are parameters, `rsi` starts as the length, and
the loop value `(lo, hi, res)` holds the bounds `rcx` and `rsi` and the result register `rax`. The
loop leaves at a return, and the program returns `res`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def bsearchRegs₀ (rdi rsi rdx rax rsp : BitVec 64) (r₀ : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic (BitVec 64) from
  ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rax, rax), (.rsp, rsp)]⦄
  (bsearchLoops r₀ ra) ⪯[ofStateRepr MachineData.dmem] bsearchRegs₀
  ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧ t.regs.get64 .rax ≐ v,
    estack⟨⟩)⦄
  using [bsearchLoops, St.RefSpec.forIn_exit_bind _ _ _ (_, _, _)]
  invariants
  · fun _ t (v : BitVec 64 × BitVec 64 × BitVec 64) => match v with
      | (lo, hi, res) =>
        RegsRel [(.rdi, rdi), (.rdx, rdx), (.rsp, rsp), (.rcx, lo), (.rsi, hi), (.rax, res)] t
  · fun l t (v : BitVec 64 × BitVec 64 × BitVec 64) => match v with
      | (lo, hi, res) =>
        l = ra ∧ t.regs.get64 .rsp = r₀ + 8 ∧ RegsRel [(.rcx, lo), (.rsi, hi), (.rax, res)] t
  · fun _ _ (_ : BitVec 64 × BitVec 64 × BitVec 64) => False
  with finish

sym_simp_def bsearchRegs (rdi rsi rdx rax : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    StateT DataMem Demonic (BitVec 64) from bsearchRegs₀ rdi rsi rdx rax rsp rsp ra
  using kraken [bsearchRegs₀, St.condState_const, CondCode.cmp_be_eq_true, CondCode.cmp_l_eq_true,
    CondCode.cmp_le_eq_true, Bool.not_eq_true', BitVec.take_eq_setWidth]

theorem bsearchRegs.refines (rdi rsi rdx rax : BitVec 64) (rsp : BitVec 64) (ra : Int64) :
    ⦃RegsRel [(.rdi, rdi), (.rsi, rsi), (.rdx, rdx), (.rax, rax), (.rsp, rsp)]⦄
      (bsearchLoops rsp ra) ⪯[ofStateRepr MachineData.dmem] (bsearchRegs rdi rsi rdx rax rsp ra)
      ⦃fun _ _ _ => True; (fun l v t => l = ra ∧ t.regs.get64 .rsp = rsp + 8 ∧
        t.regs.get64 .rax ≐ v, estack⟨⟩)⦄ :=
  bsearchRegs.synth_spec rdi rsi rdx rax rsp ra ▸ bsearchRegs₀.synth_spec rdi rsi rdx rax rsp rsp ra

/--
info: def Distillery.Kraken.bsearchRegs : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic (BitVec 64) :=
fun rdi rsi rdx rax rsp ra => do
  let mut a := (0#64, rsi, rax)
  repeat'
    if a.snd.fst ≤ a.fst then 
      StateT.assert fun m => retAddrAt m rsp = some ra
      a := (a.fst, a.snd.fst, 18446744073709551615#64)
      break
    else
      let x ← St.load 8 (rdi + (a.fst + (a.snd.fst - a.fst).ushiftRight 1) * 8#64)
      if x.toInt < rdx.toInt then 
        a := (a.fst + (a.snd.fst - a.fst).ushiftRight 1 + 1#64, a.snd.fst, a.snd.snd)
      else
        if x.toInt ≤ rdx.toInt then 
          StateT.assert fun m => retAddrAt m rsp = some ra
          a := (a.fst, a.snd.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1)
          break
        else
          a := (a.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1, a.snd.snd)
  pure a.snd.snd
-/
#guard_msgs in
#print bsearchRegs

end Distillery.Kraken
