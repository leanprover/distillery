import DistilleryTests.Setup.Blocks

/-!
# A table given by a list literal of 40 elements

A list literal of 33 or more elements elaborates to a tree of `let` bindings, one for each chunk of
five elements. The rule `wrp_cells` asks for one refinement per cell, and the run unrolls the
membership in the table with the `@[distill_rintro]` rule `forall_mem_cons_intro`. The matcher of
`Sym` zeta-reduces a `let` in the target, but the discrimination tree of `Sym.getMatch` gives a `let`
the key `.other` and does not offer the rule. So the run introduces a generic cell, and no spec
applies to it. The test pins this failure; a discrimination tree whose keys see through `let`
changes its message.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ListLiteral

attribute [local distill] wrp_bind wrp_pure

noncomputable def c : BlockM CS Unit := setC 7

/-- error: No spec found for program b✝. -/
#guard_msgs in
synth_def tbl32 : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, c), (2, c), (3, c), (4, c), (5, c), (6, c), (7, c), (8, c), (9, c), (10, c), (11, c), (12, c), (13, c), (14, c), (15, c), (16, c), (17, c), (18, c), (19, c), (20, c), (21, c), (22, c), (23, c), (24, c), (25, c), (26, c), (27, c), (28, c), (29, c), (30, c), (31, c), (32, c), (33, c), (34, c), (35, c), (36, c), (37, c), (38, c), (39, c), (40, c)])
    ⪯[ofStateRepr view] tbl32 ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [wrp_cells (I := fun _ => True), c] with finish

end Distillery.Blocks.ListLiteral
