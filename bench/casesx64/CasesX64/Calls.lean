import Demo.CfgRewrite
import Demo.InstrCall
import Demo.Swap.Instr
import Distillery.Tactic.Distill.Command

/-!
# `X64Calls`: calls to one callee

The concrete program `calls n` is one block of `n` instructions `callq _swap` followed by `retq`.
The hypothesis `hs` declares the function `_swap` with the text `swap`. The rule `RefSpec.call`
turns each call into `callInstr` of `swapInstr`, whose spec `swapInstr.synth_spec` is keyed on the
body `FunDecls.body "_swap"` and proves the `wrp` of the callee in the precondition of the rule. The
family stresses the call rule, which the run applies `n` times with the same callee spec. No `vcgen`
case corresponds to this family.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr

namespace DistillBench.X64Calls

def calls : Nat → Program
  | 0 => [.instr (.regular .W64 .W64 .ret)]
  | n+1 =>
    .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_swap") .after_current_instruction)))) ::
    calls n

attribute [distill_simp, kraken_sym_simp] calls

end DistillBench.X64Calls
