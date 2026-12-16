import Demo.InstrCall
import Demo.Swap.Instr

/-!
# A call at the instruction layer

`caller` calls `_swap` and returns. The call becomes `callInstr` of the abstract callee `k`. The
hypothesis `hk` is the spec of the body of `_swap` for `k`, and the refinement of `swap` has the
form of `hk`. The precondition of the call rule `wrp_call` is the `wrp` of that body and
`k (rsp - 8) v` for every return address `v`, and the run proves it with `hk`. Two calls in sequence
are defined: a call pushes an unknown word into the return slot, so the slot stays mapped for the
next call.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRel)
open scoped Program.WP

set_option experimental.vcgen true

namespace Distillery.Kraken.Tests.Call

/-
_caller:
  callq _swap
  retq
-/
def caller : Program := [
  .label "_caller",
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_swap") .after_current_instruction)))),
  .instr (.regular .W64 .W64 .ret)]

attribute [local distill_simp, local kraken_sym_simp] caller

distill_def callerA [Host] [FunDecls] [Embeds caller] (g : Fragment) (hg : FunDecls.at (label "_swap") = some g)
    (k : BitVec 64 → Int64 → BlockM MachineData Unit)
    (hk : ∀ (r : BitVec 64) (ra : Int64),
      ⦃fun s => s.regs.get64 .rsp = r ∧ s.retAddr = some ra⦄ g.prog ⪯[ofStateRepr abs] (k r ra)
        ⦃fun _ _ => ⊤; AddrRel r ra⦄)
    (r₀ : BitVec 64) (ra : Int64) : BlockM MachineData Unit from
  ⦃fun s => s.regs.get64 .rsp = r₀ ∧ s.retAddr = some ra⦄ caller ⪯[ofStateRepr abs] callerA
    ⦃fun _ _ => ⊤; AddrRel r₀ ra⦄
  using [refines_cfg (p := caller) (habs := abs_regs), wrp_call hg, hk] with finish

/--
info: def Distillery.Kraken.Tests.Call.callerA : [Host] →
  (BitVec 64 → Int64 → BlockM MachineData Unit) → BitVec 64 → Int64 → BlockM MachineData Unit :=
fun [Host] k r₀ ra =>
  Program.loop caller r₀
    (Table.get
      [(none, pure PUnit.unit),
        (some "_caller", do
          callInstr k
          exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8) ra)])
-/
#guard_msgs in
#print callerA

-- The refinement of `swap` has the form of `hk` for the callee `swapInstr`.
example [Host] [FunDecls] [Embeds swap] :
    ∀ (r : BitVec 64) (ra : Int64),
      ⦃fun s => s.regs.get64 .rsp = r ∧ s.retAddr = some ra⦄ (⟨swap⟩ : Fragment).prog
        ⪯[ofStateRepr abs] (swapInstr r ra) ⦃fun _ _ => ⊤; AddrRel r ra⦄ :=
  fun r ra => swapInstr.synth_spec r ra

/-! ## Two calls in sequence

A call pushes an unknown word into the return slot, so the slot is mapped for the next call at the
same stack pointer. -/

noncomputable def retK (r : BitVec 64) (ra : Int64) : BlockM MachineData Unit := do
  modifyIf (fun _ => True) (setReg64 .rsp fun _ => r + 8#64)
  throw ra

example (s : MachineData) (h : (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) 8).isSome = true) :
    wp (callInstr retK >>= fun _ => callInstr retK) (fun _ _ => True) (fun _ _ => True, estack⟨⟩) s := by
  simp only [callInstr, retK, MonadicWP.wp_bind_eq, wp_peek, ExceptT.wp_tryCatch, wp_modifyIf_fun,
    wp_pushUnknown_fun, wp_throw_block]
  simpa [setReg64, MachineData.dmem_push64, MachineData.regs_push64, BitVec.sub_add_cancel, Mem.loadInt_storeInt_64] using h

end Distillery.Kraken.Tests.Call
