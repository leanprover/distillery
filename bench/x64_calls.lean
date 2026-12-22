import Driver
import CasesX64.Calls

/-! # `X64Calls`, engine measurements

The size `n` is the number of calls. The `sym_simp_synth` step uses the rewrite rules of the
straight-line stack frame tests of the demo.

Kraken's model takes the meaning of a call from the instance `FunDecls`, not from the host program.
So the callee spec `swapInstr.synth_spec` has the premise `FunDecls.at (label "_swap") = some
⟨swap⟩`, and every call site gets a verification condition for it. `grind` closes each one at about
30 M instructions, and that cost measures kraken's model, not the engine. The bench binds the
premise as the hypothesis `hs` and closes each such verification condition by `exact hs`, which
costs as much as `sorry`. `grind` closes the other verification conditions. -/

open Lean Meta Elab Std.WP Lean.Order Distillery DistillBench Distillery.Kraken Distillery.Kraken.AInstr
open DistillBench.X64Calls
open Distillery.Concretization (ofStateRepr)
open scoped Program.WP

set_option experimental.vcgen true

def mk (n : Nat) : MetaM Problem := return {
  binders := #[← `(bracketedBinder| [Host]), ← `(bracketedBinder| [FunDecls]),
    ← `(bracketedBinder| [Embeds (calls $(quote n))]),
    ← `(bracketedBinder| [Embeds swap]),
    ← `(bracketedBinder| (hs : FunDecls.at (label "_swap") = some ⟨swap⟩)),
    ← `(bracketedBinder| (r₀ : BitVec 64)), ← `(bracketedBinder| (ra : Int64))]
  stmt := ← `(⦃fun s => s.regs.get64 .rsp = r₀ ∧ s.retAddr = some ra⦄ (calls $(quote n))
    ⪯[ofStateRepr abs] (?_ : BlockM MachineData Unit) ⦃fun _ _ => ⊤; AddrRel r₀ ra⦄) }

def loopsPost : List Name := [``calls, ``Program.loop, ``Program.entryNext,
  ``Program.firstLabel_nil, ``Program.firstLabel_cons, ``Program.table, ``Program.entries,
  ``Program.blocks_eq, ``List.filterMap_cons, ``List.filterMap_nil, ``List.reverse_nil,
  ``Option.some.injEq, ``reduceCtorEq, ``jumpTo_none, ``cfgLoop_eq_throw, ``List.foldr_nil,
  ``tryCatch_bind_assoc, ``tryCatch_modifyIf_bind, ``tryCatch_exitIf_cfgLoop, ``stayIn_setReg64_rsp,
  ``BitVec.reduceSLT, ``Bool.not_true, ``eq_self_iff_true, ``implies_true, ``bind_assoc,
  ``AInstr.exitIf_bind, ``bind_pure_unit, ``pure_bind]

def solve (n : Nat) (goal : MVarId) : MetaM (List MVarId) := do
  solveUsingTactic goal (← `(tactic| distill [refines_cfg (p := calls $(quote n)) (habs := abs_regs)]))

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

#eval runFamily "X64Calls" mk [] solve `(tactic| first | with_reducible exact hs | grind) [150, 300, 450]
  (symSimp? := some (`kraken, loopsPost))
