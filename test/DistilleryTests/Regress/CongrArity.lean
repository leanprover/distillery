import DistilleryTests.Setup.Blocks

/-!
# A `distill_congr` rule of arity 4

`distill_congr abs_mix4 mix4` declares the rule of the function `mix4` of four arguments. In
`prog x`, the value of the write `setV (mix4 y x y y)` mentions the variable `y` of the entry of
`pure (x + 1)`, so the value solver abstracts it by `abs_mix4`. The rule `ModTwo.abs_mix4` of `add4` relates
the arguments and the result by `ModTwo`, and the test pins its statement.

The bug: `distill_congr` built the proof of the rule from the lemma `PureRefinement.congrₙ` of the
arity `n`, and the library had these lemmas only for `n ≤ 3`. So the command rejected `mix4`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.CongrArityTest

def mix4 (a b c d : BitVec 64) : BitVec 64 := a + b - c * d

@[local distill_pure] distill_congr abs_add1 (· + 1 : BitVec 64 → BitVec 64)
@[local distill_pure] distill_congr abs_mix4 mix4

/--
info: Distillery.Blocks.CongrArityTest.abs_mix4 {a₁ x₁ a₂ x₂ a₃ x₃ a₄ x₄ : BitVec 64} {P₁ P₂ P₃ P₄ : Prop}
  (h₁ : PureRefinement a₁ x₁ P₁ Eq) (h₂ : PureRefinement a₂ x₂ P₂ Eq) (h₃ : PureRefinement a₃ x₃ P₃ Eq)
  (h₄ : PureRefinement a₄ x₄ P₄ Eq) : PureRefinement (mix4 a₁ a₂ a₃ a₄) (mix4 x₁ x₂ x₃ x₄) (P₁ ∧ P₂ ∧ P₃ ∧ P₄) Eq
-/
#guard_msgs in
#check abs_mix4

def ModTwo (a x : Nat) : Prop := a % 2 = x % 2

def add4 (a b c d : Nat) : Nat := a + b + c + d

distill_congr ModTwo.abs_mix4 add4 : ModTwo → ModTwo → ModTwo → ModTwo → ModTwo :=
  fun a₁ x₁ a₂ x₂ a₃ x₃ a₄ x₄ h₁ h₂ h₃ h₄ => by
    simp only [ModTwo, add4] at *; omega

/--
info: Distillery.Blocks.CongrArityTest.ModTwo.abs_mix4 {a₁ x₁ a₂ x₂ a₃ x₃ a₄ x₄ : Nat} {P₁ P₂ P₃ P₄ : Prop}
  (h₁ : PureRefinement a₁ x₁ P₁ ModTwo) (h₂ : PureRefinement a₂ x₂ P₂ ModTwo) (h₃ : PureRefinement a₃ x₃ P₃ ModTwo)
  (h₄ : PureRefinement a₄ x₄ P₄ ModTwo) :
  PureRefinement (add4 a₁ a₂ a₃ a₄) (add4 x₁ x₂ x₃ x₄) (P₁ ∧ P₂ ∧ P₃ ∧ P₄) ModTwo
-/
#guard_msgs in
#check ModTwo.abs_mix4

noncomputable def setV (v : BitVec 64) : BlockM CS Unit := setC v

@[local distill] theorem RefSpec.setV {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} (v w : BitVec 64) :
    ⦃fun s => PureRefinement v w True Eq ∧ Q () () ⟨v, s.zf⟩⦄
      (CongrArityTest.setV v) ⪯[ofStateRepr view]
          (modifyIf (fun _ => True) fun _ => w : BlockM (BitVec 64) Unit) ⦃Q; E⦄ := ⟨fun s h => by
  obtain rfl : v = w := h.1.rel
  exact (RefSpec.setC (Q := Q) (E := E) v).le_wrp s h.2⟩

noncomputable def prog (x : BitVec 64) : BlockM CS Unit := do
  let y ← (pure (x + 1) : BlockM CS (BitVec 64))
  setV (mix4 y x y y)

distill_def progA (x : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (prog x) ⪯[ofStateRepr view] progA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [prog]

/--
info: def Distillery.Blocks.CongrArityTest.progA : BitVec 64 → BlockM (BitVec 64) Unit :=
fun x => do
  let y ← pure (x + 1)
  modifyIf (fun x => True) fun x_1 => mix4 y x y y
-/
#guard_msgs in
#print progA

end Distillery.Blocks.CongrArityTest
