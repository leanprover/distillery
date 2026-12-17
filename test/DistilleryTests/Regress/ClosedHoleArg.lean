import DistilleryTests.Setup.Blocks

/-!
# A hole applied to a closed term

In `prog`, the bind receives the value of `pure 5`. The value solver gives the abstract value `5`, so
the goal of the continuation has the abstract program `?k 5`: a hole applied to a closed term of a
type with more than one value. The run assigns the constant function `fun _ => ?b` to `?k`, and `?b`
takes the abstraction of `setC 5`.

The test pins the deviation "synthesis holes in their context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ClosedHoleArg

attribute [local distill] wrp_bind

@[local distill] theorem wrp_pure_B {α : Type} (c a : α) {Q : α → α → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    (fun s => PureRefinement c a True Eq ∧ Q c a s)
      ⊑ wrp (ofStateRepr view) (pure c : BlockM CS α) (pure a : BlockM (BitVec 64) α) Q E :=
  fun s h => Spec.pure_plain (Q := Q) (E := E) c a s h.2

noncomputable def prog : BlockM CS Unit := do
  let x ← (pure 5 : BlockM CS (BitVec 64))
  setC x

distill_def progA : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ prog ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.ClosedHoleArg.progA : BlockM (BitVec 64) Unit :=
do
  let _ ← pure 5
  modifyIf (fun x => True) fun x => 5
-/
#guard_msgs in
#print progA

end Distillery.Blocks.ClosedHoleArg
