import Demo.CfgRewrite
import Demo.Zip.Instr

/-!
# The structured program of `zipWithAdd`

`zipWithAddLoops` is the block loop `zipWithAddInstr` rewritten by the equations of `Demo.CfgRewrite`: the
entry test is a `condState`, the loop block a `repeat'` loop that continues on its jump to itself
and leaves it by the return. `zipWithAddLoops.refines` is the refinement of `zipWithAddInstr`,
rewritten along `zipWithAddLoops.synth_spec`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Program.WP

namespace Distillery.Kraken

theorem zipWithAdd.label_ne [Host] [Embeds zipWithAdd] :
    (label "LBB0_2" = label "LBB0_3") = False :=
  Program.label_eq_false (p := zipWithAdd) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zipWithAdd.label_ne' [Host] [Embeds zipWithAdd] :
    (label "LBB0_3" = label "LBB0_2") = False :=
  Program.label_eq_false (p := zipWithAdd) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

synth_def zipWithAddLoops [Host] [Embeds zipWithAdd] (r₀ : BitVec 64) (ra : Int64) :
    BlockM MachineData Unit from zipWithAddInstr r₀ ra = zipWithAddLoops
  by sym_simp_synth kraken [zipWithAddInstr, zipWithAdd, Program.loop, Program.entryNext, Table.get_cons,
    Program.table, List.filterMap_cons, List.filterMap_nil, Option.map_some, Option.map_none,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq,
    reduceCtorEq, zipWithAdd.label_ne, zipWithAdd.label_ne', jumpTo_none, jumpTo_some,
    Table.get?_cons, Table.get?_nil, Table.erase_cons, Table.erase_nil, Option.isSome_some,
    Option.isSome_none, Option.getD_some, cfgLoop_header, cfgLoop_eq_throw, ThrowsOnly.pure,
    ThrowsOnly.throw, ThrowsOnly.bind, ThrowsOnly.map, ThrowsOnly.forIn, ThrowsOnly.tryCatch,
    ThrowsOnly.modifyIf, ThrowsOnly.peek, ThrowsOnly.exitIf, ThrowsOnly.branch,
    ThrowsOnly.condState, ne_eq, not_false_eq_true, and_true, implies_true, forall_const, or_true,
    true_or, or_false, false_or, ite_true, ite_false, ite_self, ExceptT.throw_bind,
    AInstr.exitIf_bind, pure_done_eq, BlockLoop.bind_map, condState_map, throw_label_step, map_exitIf,
    condState_exitIf_map, condState_map_exitIf, map_bind_exitIf, condState_bind_exitIf_map,
    condState_map_bind_exitIf, FixLoop.forIn_map_done, forIn_exitIf, forIn_bind_exitIf,
    forIn_bind_exitIf_eta, FixLoop.forIn_throw, bind_assoc, condState_true, condState_false,
    stayIn_setReg64_rsp, BitVec.reduceSLT, Bool.not_true, BitVec.xor_self, BitVec.setWidth_zero]

theorem zipWithAddLoops.refines [Host] [FunDecls] [Embeds zipWithAdd] (r₀ : BitVec 64) (ra : Int64) :
    ⦃fun s => s.regs.get64 .rsp = r₀ ∧ s.retAddr = some ra⦄ zipWithAdd ⪯[ofStateRepr abs] (zipWithAddLoops r₀ ra) ⦃fun _ _ => ⊤; AddrRel r₀ ra⦄ :=
  zipWithAddLoops.synth_spec r₀ ra ▸ zipWithAddInstr.synth_spec r₀ ra

/--
info: def Distillery.Kraken.zipWithAddLoops : BitVec 64 → Int64 → BlockM MachineData Unit :=
fun r₀ ra =>
  condState (fun st => CondCode.le.cmp (st.regs.rcx.toBitVec &&& st.regs.rcx.toBitVec) 0#64)
    (do
      modifyIf (fun s => stayIn r₀ s = true) id
      exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8#64) ra)
    do
    modifyIf (fun x => True) (setReg64 Reg64.rax fun st => 0#64)
    modifyIf (fun s => stayIn r₀ s = true) id
    { }.forIn PUnit.unit fun x x_1 => do
        modifyIf (loadOk 8 (sib 8 Reg64.rsi Reg64.rax 0))
            (loadReg 8 Reg64.r8 (sib 8 Reg64.rsi Reg64.rax 0) fun w x => w)
        modifyIf (loadOk 8 (sib 8 Reg64.rdi Reg64.rax 0))
            (loadReg 8 Reg64.r8 (sib 8 Reg64.rdi Reg64.rax 0) fun w st => w + st.regs.r8.toBitVec)
        modifyIf (storeOk 8 (sib 8 Reg64.rdx Reg64.rax 0))
            (storeWord 8 (sib 8 Reg64.rdx Reg64.rax 0) fun st => st.regs.r8.toBitVec)
        modifyIf (fun x => True) (setReg64 Reg64.rax fun st => st.regs.rax.toBitVec + 1#64)
        condState (fun st => CondCode.nz.cmp st.regs.rcx.toBitVec st.regs.rax.toBitVec)
            (do
              modifyIf (fun s => stayIn r₀ s = true) id
              pure (ForInStep.yield PUnit.unit))
            do
            modifyIf (fun s => stayIn r₀ s = true) id
            exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8#64) ra
-/
#guard_msgs in
#print zipWithAddLoops

end Distillery.Kraken
