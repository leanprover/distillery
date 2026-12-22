import Demo.CfgRewrite
import Demo.Swap.Instr

/-!
# The structured program of `swap`

`swapLoops` is the block loop `swapInstr` rewritten by the equations of `Demo.CfgRewrite`: the four steps of
`swap` followed by the return.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Program.WP

namespace Distillery.Kraken

sym_simp_def swapLoops [Host] [Embeds swap] (r₀ : BitVec 64) (ra : Int64) :
    BlockM MachineData Unit from swapInstr r₀ ra
  using kraken [swapInstr, swap, Program.loop, Program.entryNext, Table.get_cons, Program.table,
    List.filterMap_cons, List.filterMap_nil, Option.map_some, Option.map_none, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq, reduceCtorEq,
    jumpTo_none, jumpTo_some, Table.get?_cons, Table.get?_nil, Table.erase_cons, Table.erase_nil,
    Option.isSome_some, Option.isSome_none, Option.getD_some, cfgLoop_header, cfgLoop_eq_throw,
    ThrowsOnly.pure, ThrowsOnly.throw, ThrowsOnly.bind, ThrowsOnly.map, ThrowsOnly.forIn,
    ThrowsOnly.tryCatch, ThrowsOnly.modifyIf, ThrowsOnly.peek, ThrowsOnly.exitIf, ThrowsOnly.branch,
    ThrowsOnly.condState, ne_eq, not_false_eq_true, and_true, implies_true, forall_const, or_true,
    true_or, or_false, false_or, ite_true, ite_false, ite_self, ExceptT.bind_throw,
    AInstr.exitIf_bind, pure_done_eq, BlockLoop.bind_map, condState_map, throw_label_step, map_exitIf,
    condState_exitIf_map, condState_map_exitIf, map_bind_exitIf, condState_bind_exitIf_map,
    condState_map_bind_exitIf, FixLoop.forIn_map_done, forIn_exitIf, forIn_bind_exitIf,
    forIn_bind_bind_exitIf, forIn_bind3_exitIf, forIn_bind4_exitIf, forIn_bind5_exitIf,
    forIn_bind6_exitIf, forIn_bind_exitIf_eta, FixLoop.forIn_throw, bind_assoc, condState_true,
    condState_false, stayIn_setReg64_rsp, BitVec.reduceSLT, Bool.not_true]



theorem swapLoops.eq_fun [Host] [Embeds swap] : swapInstr = swapLoops :=
  funext fun r₀ => funext (swapLoops.synth_spec r₀)

theorem swapLoops.refines [Host] [FunDecls] [Embeds swap] (hs : FunDecls.at (label "_swap") = some ⟨swap⟩)
    (r₀ : BitVec 64) (ra : Int64) :
    ⦃fun s => s.regs.get64 .rsp = r₀ ∧ s.retAddr = some ra⦄ swap ⪯[ofStateRepr abs] (swapLoops r₀ ra) ⦃fun _ _ => ⊤; AddrRel r₀ ra⦄ := by
  have h := swapLoops.synth_spec r₀ ra ▸ swapInstr.synth_spec hs r₀ ra
  rwa [FunDecls.body_eq hs] at h

/--
info: def Distillery.Kraken.swapLoops : BitVec 64 → Int64 → BlockM MachineData Unit :=
fun r₀ ra => do
  modifyIf (fun s => stayIn r₀ s = true) id
  modifyIf (loadOk 8 fun st => st.regs.rdi.toBitVec) (loadReg 8 Reg64.rax (fun st => st.regs.rdi.toBitVec) fun w x => w)
  modifyIf (loadOk 8 fun st => st.regs.rsi.toBitVec) (loadReg 8 Reg64.rcx (fun st => st.regs.rsi.toBitVec) fun w x => w)
  modifyIf (storeOk 8 fun st => st.regs.rdi.toBitVec)
      (storeWord 8 (fun st => st.regs.rdi.toBitVec) fun st => st.regs.rcx.toBitVec)
  modifyIf (storeOk 8 fun st => st.regs.rsi.toBitVec)
      (storeWord 8 (fun st => st.regs.rsi.toBitVec) fun st => st.regs.rax.toBitVec)
  exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8#64) ra
-/
#guard_msgs in
#print swapLoops

end Distillery.Kraken
