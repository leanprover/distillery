import Distillery.Refinement
import Distillery.PureRefinement
import Distillery.Tactic.Distill.Command

/-!
# Word abstraction: `UInt64 ↝ Int`

Machine-word values are abstracted to mathematical integers. The assertion lattice is
unchanged, so the concretization is `Concretization.id`. The abstraction is the return relation
`⌜FunRel wordVal · ·⌝`, supplied per triple. `distill` proves each arithmetic refinement with
`Refinement.pure_rel` and the `@[distill_pure]` rules below. The guard of each rule is the
no-overflow side-condition, and `finish` discharges it from the hypothesis of the example. A
genuinely overflowing program admits no refinement.
-/

open Std.WP Lean.Order Distillery

/-- The value abstraction underlying word abstraction. -/
def wordVal : UInt64 → Int := fun w => (w.toNat : Int)

/-- The word-abstraction concretization on pure computations: identity on assertions. -/
abbrev wordAbstraction : Concretization Prop Prop :=
  Concretization.id


namespace WordAbstraction

@[local distill_pure] theorem abs_add {a b : UInt64} {x y : Int} {P₁ P₂ : Prop}
    (h₁ : PureRefinement a x P₁ (FunRel wordVal)) (h₂ : PureRefinement b y P₂ (FunRel wordVal)) :
    PureRefinement (a + b) (x + y) (P₁ ∧ P₂ ∧ x + y < 2 ^ 64) (FunRel wordVal) := by
  intro ⟨hP₁, hP₂, h⟩
  have ha := h₁ hP₁
  have hb := h₂ hP₂
  simp only [funRel_iff, wordVal] at ha hb h ⊢
  subst ha hb
  have h' : a.toNat + b.toNat < 2 ^ 64 := by omega
  simp only [UInt64.toNat_add, Nat.mod_eq_of_lt h']
  omega

@[local distill_pure] theorem abs_mul {a b : UInt64} {x y : Int} {P₁ P₂ : Prop}
    (h₁ : PureRefinement a x P₁ (FunRel wordVal)) (h₂ : PureRefinement b y P₂ (FunRel wordVal)) :
    PureRefinement (a * b) (x * y) (P₁ ∧ P₂ ∧ x * y < 2 ^ 64) (FunRel wordVal) := by
  intro ⟨hP₁, hP₂, h⟩
  have ha := h₁ hP₁
  have hb := h₂ hP₂
  simp only [funRel_iff, wordVal] at ha hb h ⊢
  subst ha hb
  have h' : a.toNat * b.toNat < 2 ^ 64 := by exact_mod_cast h
  simp only [UInt64.toNat_mul, Nat.mod_eq_of_lt h']
  rfl

@[local distill_pure] theorem abs_sub {a b : UInt64} {x y : Int} {P₁ P₂ : Prop}
    (h₁ : PureRefinement a x P₁ (FunRel wordVal)) (h₂ : PureRefinement b y P₂ (FunRel wordVal)) :
    PureRefinement (a - b) (x - y) (P₁ ∧ P₂ ∧ y ≤ x) (FunRel wordVal) := by
  intro ⟨hP₁, hP₂, h⟩
  have ha := h₁ hP₁
  have hb := h₂ hP₂
  simp only [funRel_iff, wordVal] at ha hb h ⊢
  subst ha hb
  have h' : b ≤ a := (by omega : b.toNat ≤ a.toNat)
  simp only [UInt64.toNat_sub_of_le _ _ h']
  omega

@[local distill_pure low] theorem abs_wordVal {c : UInt64} :
    PureRefinement c (wordVal c) True (FunRel wordVal) :=
  PureRefinement.funRel

attribute [local distill] Refinement.pure_rel

/-- Addition abstracts to integer addition when it does not overflow. -/
example (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    ⦃(⊤ : Prop)⦄ (pure (a + b) : Id UInt64)
      ⪯[wordAbstraction] (do Demonic.assert True; pure (wordVal a + wordVal b) : Demonic Int)
      ⦃(⌜FunRel wordVal · ·⌝)⦄ := by
  distill simp [wordVal] with finish

/-- Multiplication abstracts to integer multiplication when it does not overflow. -/
example (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    ⦃(⊤ : Prop)⦄ (pure (a * b) : Id UInt64)
      ⪯[wordAbstraction] (do Demonic.assert True; pure (wordVal a * wordVal b) : Demonic Int)
      ⦃(⌜FunRel wordVal · ·⌝)⦄ := by
  distill simp [wordVal] with finish

/-- Subtraction abstracts to integer subtraction when it does not underflow (`b ≤ a`). -/
example (a b : UInt64) (h : b ≤ a) :
    ⦃(⊤ : Prop)⦄ (pure (a - b) : Id UInt64)
      ⪯[wordAbstraction] (do Demonic.assert True; pure (wordVal a - wordVal b) : Demonic Int)
      ⦃(⌜FunRel wordVal · ·⌝)⦄ := by
  distill simp [wordVal] with finish

/-- A genuinely overflowing addition has no word abstraction: the no-overflow equation that
`wrp_pure` demands is false, since `2^63 + 2^63` wraps to `0`. -/
example : wordVal (2 ^ 63) + wordVal (2 ^ 63) ≠ wordVal ((2 ^ 63) + (2 ^ 63) : UInt64) := by
  decide +kernel

end WordAbstraction
