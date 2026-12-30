import DistilleryTests.Regress.HolePatterns

/-!
# The test of a key after `simp` visited it

The hypothesis `¬ some 1 = none` of the second premise of `RefSpec.keyed` reaches the simp set of the run
before the run tests the key `some 1` against the key `none`. The simp set leaves `some 1 = none` as it is,
and the test of a key also decides equations between constructors. So the test uses an empty cache.

The test pins `decideTest` of the module `Distillery.Tactic.Distill.Holes`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.HolePatterns

attribute [local distill_pure low] PureRefinement.refl
attribute [local distill_pure] abs_pair abs_add
attribute [local distill high] RefSpec.setW

noncomputable def keyed (o : Option Nat) : BlockM CS Unit :=
  match o with | none => setC 1 | some _ => setC 2

theorem RefSpec.keyed (o : Option Nat) {F : Option Nat → BlockM W Unit} (ho : o = none ∨ o = some 1)
    (h₁ : ⦃fun _ => True⦄ (setC 1) ⪯[ofStateRepr view] (F none)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄)
    (h₂ : ¬ some 1 = (none : Option Nat) → ⦃fun _ => True⦄ (setC 2) ⪯[ofStateRepr view] (F (some 1))
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.keyed o) ⪯[ofStateRepr view] (F o)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  obtain rfl | rfl := ho
  · exact h₁
  · exact h₂ (by simp)

distill_def keyedA (o : Option Nat) (ho : o = none ∨ o = some 1) : BlockM W Unit from
  ⦃fun _ => True⦄ (keyed o) ⪯[ofStateRepr view] keyedA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.keyed o ho] with finish

/--
info: def Distillery.Blocks.HolePatterns.keyedA : Option Nat → BlockM W Unit :=
fun o => if o = none then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2
-/
#guard_msgs in
#print keyedA

end Distillery.Blocks.HolePatterns
