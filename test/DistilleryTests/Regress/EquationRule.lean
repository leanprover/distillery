import DistilleryTests.Setup.Blocks

/-!
# An equation in the list of `distill` rewrites the program

The program `body 0` is an opaque constant, so no rule applies to it. The hypothesis
`h : body 0 = setC 7` in the list `distill [h]` rewrites `body 0` to `setC 7`, and the rule
`RefSpec.setC` applies to the result. `distill` takes an equation `h : l = r` as `vcgen [h]` of core
takes it: as a simp lemma, which becomes a spec keyed on `l`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.EquationRule

noncomputable opaque body (n : Nat) : BlockM CS Unit := setC 0

distill_def bodyA (h : body 0 = setC 7) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (body 0) ⪯[ofStateRepr view] bodyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [h]

/--
info: def Distillery.Blocks.EquationRule.bodyA : BlockM (BitVec 64) Unit :=
modifyIf (fun x => True) fun x => 7
-/
#guard_msgs in
#print bodyA

end Distillery.Blocks.EquationRule
