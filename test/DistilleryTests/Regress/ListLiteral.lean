import DistilleryTests.Setup.Blocks

/-!
# A table given by a list literal of 32 elements

A list literal of 32 or more elements elaborates to a tree of `have` bindings, one for each chunk
of five elements, not to a chain of `List.cons`. The rule `wrp_cells` asks for one refinement per
cell of the table, and the run unrolls the membership in the table by the `simp` lemma for
`List.cons`. The simp methods of the run substitute a `have` whose variable occurs at most once in
its body (`zetaLinear`), so the unrolling reaches every cell. The test pins the simp methods of
`Distillery/Tactic/VCGen/Frontend.lean`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ListLiteral

attribute [local distill] wrp_bind wrp_pure

noncomputable def c : BlockM CS Unit := setC 7

distill_def tbl32 : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, c), (2, c), (3, c), (4, c), (5, c), (6, c), (7, c), (8, c), (9, c), (10, c), (11, c), (12, c), (13, c), (14, c), (15, c), (16, c), (17, c), (18, c), (19, c), (20, c), (21, c), (22, c), (23, c), (24, c), (25, c), (26, c), (27, c), (28, c), (29, c), (30, c), (31, c), (32, c)])
    ⪯[ofStateRepr view] tbl32 ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  distill [wrp_cells (I := fun _ => True), c] with finish

end Distillery.Blocks.ListLiteral
