import DistilleryTests.Setup.Blocks

/-!
# The hole of a vacuous branch

The split of `if true = true then setC 1 else setC 2` closes the `else` branch by its hypothesis
`¬True`. Without the hole of `setC 2`, `synth_def` failed with an error that the value of `vacIte`
has holes. The rule `RefSpec.pick` has the same situation in a premise `true = false → …`, which
simplifies to `True`.

The run distills such a vacuous branch as dead code, as it distills the continuation of a `throw`:
the run discards the proof of the branch, and the abstract program keeps both branches of the
concrete program. The test pins the deviation "one worklist" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace VacuousBranchTest

distill_def vacIte : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (if true = true then setC 1 else setC 2) ⪯[ofStateRepr view] vacIte
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄

/--
info: def VacuousBranchTest.vacIte : BlockM (BitVec 64) Unit :=
if True then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2
-/
#guard_msgs in
#print vacIte

noncomputable def one : BlockM CS Unit := setC 1

def pick (a _b : BlockM (BitVec 64) Unit) : BlockM (BitVec 64) Unit := a

theorem RefSpec.pick {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    {a b : BlockM (BitVec 64) Unit}
    (h : ⦃I⦄ (setC 1) ⪯[ofStateRepr view] a ⦃fun _ _ => I; E⦄)
    (_ : true = false → ⦃I⦄ (setC 2) ⪯[ofStateRepr view] b ⦃fun _ _ => I; E⦄) :
    ⦃I⦄ one ⪯[ofStateRepr view] (VacuousBranchTest.pick a b) ⦃fun _ _ => I; E⦄ := h

distill_def vacTriple : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ one ⪯[ofStateRepr view] vacTriple
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.pick (I := fun _ => True)] with finish

/--
info: def VacuousBranchTest.vacTriple : BlockM (BitVec 64) Unit :=
pick (modifyIf (fun x => True) fun x => 1) (modifyIf (fun x => True) fun x => 2)
-/
#guard_msgs in
#print vacTriple

end VacuousBranchTest
