import DistilleryTests.Setup.Blocks

/-!
# `distill … until p`

`distill … until p` follows core `vcgen … until p`: the run stops at the first goal whose concrete
program matches the pattern `p`, and returns that goal. A hole `_` in `p` matches any argument.

The test pins the deviation "the frontend of `distill`" (`D11`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.Until

noncomputable def setA (v : BitVec 64) : BlockM (BitVec 64) Unit := modifyIf (fun _ => True) fun _ => v

theorem RefSpec.setC_setA (v : BitVec 64) {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => Q () () ⟨v, s.zf⟩⦄ (setC v) ⪯[ofStateRepr view] (setA v) ⦃Q; E⦄ :=
  RefSpec.setC v

attribute [local distill] RefSpec.setC_setA

/-! `until setC 8` stops before `setC 8`, after the steps of `RefSpec.bind` and `RefSpec.setC 7`. -/

example : ⦃fun _ => True⦄ (setC 7 >>= fun _ => setC 8) ⪯[ofStateRepr view]
    (setA 7 >>= fun _ => setA 8) ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill until setC 8
  exact (RefSpec.setC 8).le_wrp _ trivial

/-! `until setC _` stops before `setC 7`. A second run of `distill` proves the goal of `setC 7`. -/

example : ⦃fun _ => True⦄ (setC 7 >>= fun _ => setC 8) ⪯[ofStateRepr view]
    (setA 7 >>= fun _ => setA 8) ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill until setC _
  distill

/-! After `apply Subtype.mk`, the goal is the application `(fun a => ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄) ?val`.
`until` reads the program type from the weak head normal form of the goal. -/

noncomputable example : { a : BlockM (BitVec 64) Unit // ⦃fun _ => True⦄ (setC 7 >>= fun _ => setC 8)
    ⪯[ofStateRepr view] a ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ } := by
  apply Subtype.mk
  distill until setC 8
  distill

end Distillery.Blocks.Until
