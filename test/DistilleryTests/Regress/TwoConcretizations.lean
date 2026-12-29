import DistilleryTests.Setup.Blocks

/-!
# One spec under two concretizations in one run

The spec of `block` holds under `ofStateRepr view`. After `open scoped Distillery.WithInv`, the run
starts under `G = (ofStateRepr view).withInv I` and continues with the argument of `block` under
`ofStateRepr view`. The first example applies `RefSpec.bind` and the second one splits an `if` under both
concretizations. The third example applies `RefSpec.withInv` twice, for two invariants. The
concretization is part of the key of a cached spec rule, and a parameter of a cached split rule.

The test pins the deviation "rule construction for `wrp` specs" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)
open scoped Distillery.WithInv

namespace Distillery.Blocks.TwoConcretizations

noncomputable abbrev G := (ofStateRepr view).withInv fun s => s.zf = false

def block {σ : Type} (c : BlockM σ Unit) : BlockM σ Unit := c

@[local distill] theorem RefSpec.block {c : BlockM CS Unit} {a : BlockM (BitVec 64) Unit}
    {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃wrp (ofStateRepr view) c a Q E⦄ (block c) ⪯[ofStateRepr view] (block a) ⦃Q; E⦄ :=
  ⟨PartialOrder.rel_refl⟩

noncomputable def setA (v : BitVec 64) : BlockM (BitVec 64) Unit := modifyIf (fun _ => True) fun _ => v

example : ⦃fun _ => True⦄ (do setC 1; block (do setC 2; setC 3))
    ⪯[G] (do setA 1; block (do setA 2; setA 3))
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold setA
  distill with finish

example (b : Bool) : ⦃fun _ => True⦄
    (do if b then setC 1 else setC 2
        block (if b then setC 3 else setC 4))
    ⪯[G] (do if b then setA 1 else setA 2
             block (if b then setA 3 else setA 4))
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold setA
  distill with finish

example : ⦃fun _ => True⦄ (setC 1) ⪯[G.withInv fun s => s.r = s.r] (setA 1)
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold setA
  distill with finish

end Distillery.Blocks.TwoConcretizations
