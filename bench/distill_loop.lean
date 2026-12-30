import Driver
import Cases.Loop

/-! # `Loop`, engine measurements -/

open Lean Meta Elab Std.WP Lean.Order Distillery DistillBench DistillBench.Blocks DistillBench.Loop
open Distillery.Concretization (ofStateRepr)

def mk (n : Nat) : MetaM Problem := return {
  binders := #[]
  stmt := ← `(⦃(⊤ : CS → Prop)⦄
    (forIn FixLoop.mk () fun _ _ => do body $(quote n); pure (ForInStep.yield ()))
      ⪯[ofStateRepr view] (?_ : BlockM (BitVec 64) Unit)
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄)
  expected? := some (← `(forIn FixLoop.mk () fun _ _ =>
    (do bodyA $(quote n); pure (ForInStep.yield ()) : BlockM (BitVec 64) _))) }

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

#eval runTactic "Loop" mk [``body] `(tactic| distill invariants · fun _ c a _ => PureRefinement c a True (· = ·))
  `(tactic| grind) [240, 480, 720]
