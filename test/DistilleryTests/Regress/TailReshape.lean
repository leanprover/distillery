import DistilleryTests.Setup.Blocks

/-!
# A hole at a closed key after a branch

In `prog`, the branch `jnzC 1` after `decC` gives the continuation the context of the flag, and the
bind receives the value `5` of `pure 5`. The goal of the continuation has the abstract program
`?k 5`: a hole at a closed key of a type with more than one value. The run postpones `?k` and
continues at the cell `?G` of the key `5`. After the run, the single key gives `?k := fun _ => ?G`,
without a test on the key.

The test pins the deviation "synthesis holes in their context" (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.TailReshape

@[local distill] theorem wrp_pure_B {α : Type} (c a : α) {Q : α → α → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    (fun s => PureRefinement c a True Eq ∧ Q c a s)
      ⊑ wrp (ofStateRepr view) (pure c : BlockM CS α) (pure a : BlockM (BitVec 64) α) Q E :=
  fun s h => wrp_pure (Q := Q) (E := E) c a s h.2

noncomputable def prog : BlockM CS Unit := do
  decC
  jnzC 1
  let x ← (pure 5 : BlockM CS (BitVec 64))
  setC x

distill_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.TailReshape.progA : BlockM (BitVec 64) Unit :=
do
  let x ←
    do
      let z ← peek fun a => a - 1 == 0
      modifyIf (fun x => True) fun x => x - 1
      pure z
  branch (fun x_1 => !x) (Lbl.lbl 1)
  let _ ← pure 5
  modifyIf (fun x => True) fun x => 5
-/
#guard_msgs in
#print progA

end Distillery.Blocks.TailReshape
