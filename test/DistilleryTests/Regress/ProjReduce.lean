import DistilleryTests.Setup.Blocks

/-!
# Projections of constructor applications in the synthesized program

The rule `RefSpec.cell` gives the abstract program of the cell `kc` the key `kc.1`. On the cell
`(1, setC 7)`, the run synthesizes the key `(1, setC 7).fst`. `synth_def` reduces the projections
of constructor applications in the synthesized program, so the key of the definition `pr` is `1`.
The theorem `pr.synth_spec` states the refinement for the constant `pr`, and the kernel checks its
proof against the unreduced program.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ProjReduce

theorem RefSpec.cell {κ : Type} {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    (kc : κ × BlockM CS Unit) {F : κ → BlockM (BitVec 64) Unit}
    (h : ⦃I⦄ kc.2 ⪯[ofStateRepr view] (F kc.1) ⦃fun _ _ => I; E⦄) :
    ⦃I⦄ (cells [kc]) ⪯[ofStateRepr view] (cellsAt F [kc.1]) ⦃fun _ _ => I; E⦄ :=
  RefSpec.cells [kc] fun _ hm => by
    rw [List.mem_singleton] at hm
    subst hm
    exact h

distill_def pr : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, setC 7)]) ⪯[ofStateRepr view] pr
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.cell (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.ProjReduce.pr : BlockM (BitVec 64) Unit :=
cellsAt (fun a => modifyIf (fun x => True) fun x => 7) [1]
-/
#guard_msgs in
#print pr

end Distillery.Blocks.ProjReduce
