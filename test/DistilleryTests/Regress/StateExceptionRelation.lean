import DistilleryTests.Setup.Blocks

/-!
# A spec with a fixed exception relation over a state

In `BlockM`, the exception relation `Lbl → Lbl → CS → Prop` binds the concrete label, the abstract
label and the state. The spec `RefSpec.jmpC` fixes that relation to `fun l l' _ => l = l'`. The rule
built from `RefSpec.jmpC` weakens it to the relation of the goal with the VC
`∀ ec ea s, ec = ea → ec = ea`, which binds both labels before the state. A premise that binds one
label applies the relation to the label and the state, and the kernel rejects the proof.

The test pins the deviation "rule construction for `wrp` specs" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks.StateExceptionRelation

variable {Q : Unit → Unit → CS → Prop}

def jmpC (l : Nat) : BlockM CS Unit := branch (fun _ => true) (.lbl l)

@[local distill] theorem RefSpec.jmpC (l : Nat) :
    ⦃fun _ => True⦄
      (StateExceptionRelation.jmpC l) ⪯[ofStateRepr view] (branch (fun _ => true) (.lbl l) : BlockM (BitVec 64) Unit)
          ⦃Q; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_branch, ↓reduceIte] at hs
  simp only [StateExceptionRelation.jmpC, wp_branch, ↓reduceIte]
  show (ofStateRepr view).post _ Ea.1 (Lbl.lbl l) s
  rw [Concretization.post_pi]
  exact ⟨.lbl l, rfl, hs.2⟩


noncomputable def prog : BlockM CS Unit := do
  setC 5
  jmpC 3

distill_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.StateExceptionRelation.progA : BlockM (BitVec 64) Unit :=
do
  modifyIf (fun x => True) fun x => 5
  branch (fun x => true) (Lbl.lbl 3)
-/
#guard_msgs in
#print progA

end Distillery.Blocks.StateExceptionRelation
