import DistilleryTests.Setup.Blocks

/-!
# The abstract value of `pure` reaches the continuation

In `prog x`, the bind receives the value of `pure (x + 1)`. The library rule `wrp_pure_val` has the
premise `PureRefinement (x + 1) ?a ?P ?R`, which the worklist solves at once, before the
continuation. The solver assigns its solution `x + 1` to `?a`. The goal of the continuation then has the abstract program `?k (x + 1)`, and
`generalizeHoleArg?` gives it a variable `y` with the entry `PureRefinement (x + 1) y True Eq`. Both
later uses of the value abstract through the entry: `setV (x + 1)` to `fun _ => y`, and
`setV (x + 1 + 1)` to `fun _ => y + 1`.

The bug: the value equation `x + 1 = ?a` of the solution stayed open to the end of the run.
The continuation met the hole `?k ?a`, which no hole fill covers, and `wrp_bind` failed on the
continuation. The test pins the deviations "pure refinements" and "synthesis holes in their
context" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PureValTest

attribute [local distill] wrp_bind

@[local distill_pure] theorem abs_add1 {a x : BitVec 64} {P : Prop} (h : PureRefinement a x P Eq) :
    PureRefinement (a + 1) (x + 1) P Eq :=
  fun p => by rw [h p]

noncomputable def setV (v : BitVec 64) : BlockM CS Unit := setC v

@[local distill] theorem wrp_setV {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} (v w : BitVec 64) :
    (fun s => PureRefinement v w True Eq ∧ Q () () ⟨v, s.zf⟩)
      ⊑ wrp (ofStateRepr view) (setV v)
          (modifyIf (fun _ => True) fun _ => w : BlockM (BitVec 64) Unit) Q E := fun s h => by
  obtain rfl : v = w := h.1.rel
  exact wrp_setC (Q := Q) (E := E) v s h.2

noncomputable def prog (x : BitVec 64) : BlockM CS Unit := do
  let y ← (pure (x + 1) : BlockM CS (BitVec 64))
  setV y
  setV (y + 1)

distill_def progA (x : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (prog x) ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.PureValTest.progA : BitVec 64 → BlockM (BitVec 64) Unit :=
fun x => do
  let y ← pure (x + 1)
  modifyIf (fun x => True) fun x => y
  modifyIf (fun x => True) fun x => y + 1
-/
#guard_msgs in
#print progA

end Distillery.Blocks.PureValTest
