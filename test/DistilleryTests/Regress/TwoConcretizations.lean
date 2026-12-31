import DistilleryTests.Setup.Blocks

/-!
# One spec under two concretizations in one run

The run starts under `ofStateRepr reg`. The spec of `block` continues with the argument of `block` under
`ofStateRepr view`. The first example applies `RefSpec.bind` under both concretizations, and the second one
splits an `if` under both. The concretization is part of the key of a cached spec rule, and a parameter
of a cached split rule.

The test pins the deviation "rule construction for `wrp` specs" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.TwoConcretizations

def reg (s : CS) : BitVec 64 := s.r

noncomputable def setA (v : BitVec 64) : BlockM (BitVec 64) Unit := modifyIf (fun _ => True) fun _ => v

def block {σ : Type} (c : BlockM σ Unit) : BlockM σ Unit := c

variable {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}

theorem reg_eq_view : reg = view := rfl

@[local distill] theorem RefSpec.block {c : BlockM CS Unit} {a : BlockM (BitVec 64) Unit} :
    ⦃wrp (ofStateRepr view) c a Q E⦄ (block c) ⪯[ofStateRepr reg] (block a) ⦃Q; E⦄ :=
  reg_eq_view ▸ ⟨PartialOrder.rel_refl⟩

@[local distill] theorem RefSpec.setC_reg (v : BitVec 64) :
    ⦃fun s => Q () () ⟨v, s.zf⟩⦄ (setC v) ⪯[ofStateRepr reg] (modifyIf (fun _ => True) fun _ => v : BlockM (BitVec 64) Unit)
      ⦃Q; E⦄ :=
  reg_eq_view ▸ RefSpec.setC v

example : ⦃fun _ => True⦄ (do setC 1; block (do setC 2; setC 3))
    ⪯[ofStateRepr reg] (do setA 1; block (do setA 2; setA 3))
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold setA
  distill with finish

example (b : Bool) : ⦃fun _ => True⦄
    (do if b then setC 1 else setC 2
        block (if b then setC 3 else setC 4))
    ⪯[ofStateRepr reg] (do if b then setA 1 else setA 2
                           block (if b then setA 3 else setA 4))
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold setA
  distill with finish

end Distillery.Blocks.TwoConcretizations
