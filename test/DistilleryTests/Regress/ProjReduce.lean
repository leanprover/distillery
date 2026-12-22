import DistilleryTests.Setup.Blocks

/-!
# Projections of constructor applications in the synthesized program

`wrp_cells` gives the abstract program the keys `ctbl.map Prod.fst`. On the cells `[(1, setC 7)]`,
the run synthesizes the key `(1, setC 7).fst`. `synth_def` reduces the projections of constructor
applications and the beta redexes in the synthesized program, so the key of the definition `pr` is
`1`. The theorem `pr.synth_spec` states the refinement for the constant `pr`, and the kernel checks
its proof against the unreduced program.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ProjReduce

distill_def pr : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, setC 7)]) ⪯[ofStateRepr view] pr
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_cells (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.ProjReduce.pr : BlockM (BitVec 64) Unit :=
cellsAt (fun a => modifyIf (fun x => True) fun x => 7) (List.map Prod.fst [(1, setC 7)])
-/
#guard_msgs in
#print pr

end Distillery.Blocks.ProjReduce
