import DistilleryTests.Setup.Blocks

/-!
# A dead goal at a hole that a live goal filled at a variable

The rule `RefSpec.runAt` for `run n` has a dead premise about `F 0`, whose hypothesis is
`true = false`, and a premise about `F x` for every `x`. The goal of the second premise fills the
hole `?F` by the delayed assignment `?F x := ?b`. The driver runs no dead goal whose holes are
filled, so the dead goal `setC 4 ⪯ ?F 0` does not run, and `?F` is `fun x => set x`.

The test pins the deviation "synthesis holes in their context" (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.DeadFilledHole

noncomputable def run (n : BitVec 64) : BlockM CS Unit := setC n

def runAt (F : BitVec 64 → BlockM (BitVec 64) Unit) (n : BitVec 64) : BlockM (BitVec 64) Unit := F n

theorem RefSpec.runAt {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} (n : BitVec 64)
    {F : BitVec 64 → BlockM (BitVec 64) Unit}
    (_ : true = false → I ⊑ wrp (ofStateRepr view) (setC 4) (F 0) (fun _ _ => I) E)
    (h : ∀ x, ⦃I⦄ (setC x) ⪯[ofStateRepr view] (F x) ⦃fun _ _ => I; E⦄) :
    ⦃I⦄ (run n) ⪯[ofStateRepr view] (DeadFilledHole.runAt F n) ⦃fun _ _ => I; E⦄ :=
  h n

distill_def runA (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (run n) ⪯[ofStateRepr view] runA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.runAt (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.DeadFilledHole.runA : BitVec 64 → BlockM (BitVec 64) Unit :=
fun n => runAt (fun x => modifyIf (fun x => True) fun x_1 => x) n
-/
#guard_msgs in
#print runA

end Distillery.Blocks.DeadFilledHole
