import Cases.WordAbs
import Distillery.Tactic

/-!
# The `synth_def` command, end to end

Synthesize the abstract program for a concrete program directly into a definition, with its
certified refinement theorem, and confirm the synthesized program is the hand-written expected
image. The concrete program's head definition is unfolded automatically.
-/

open Std.WP Lean.Order Distillery DistillBench

synth_def chainA3 : Demonic Int from
  ⦃(⊤ : Prop)⦄ (chainC 7 3) ⪯[γw] chainA3 ⦃(⌜wordVal · = ·⌝)⦄
  by distill [chainC] <;> (simp only [wordVal, UInt64.toNat_add] at * <;> omega)

/-- The command produced a refinement theorem against the synthesized constant. -/
example : Refinement (chainC 7 3) chainA3 γw ⊤ (fun c a => ⌜wordVal c = a⌝) ⊥ := chainA3.synth_spec

/-- The synthesized program is definitionally the hand-written image. -/
example : chainA3 = chainA 7 3 := rfl

/-- A natural right-nested `do`-block: each addition reads the immediately preceding output. The
engine threads the related value through the continuation lexically, so the synthesized program
is a chain of guarded sums with no residual holes. -/
def prog : Id UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)

synth_def progA : Demonic Int from
  ⦃(⊤ : Prop)⦄ prog ⪯[γw] progA ⦃(⌜wordVal · = ·⌝)⦄
  by distill [prog] <;> (simp only [wordVal, UInt64.toNat_add] at * <;> omega)

/-- The `do`-block abstracts to the guarded chain, threading each output into the next guard. -/
example : progA = (do
    let a ← pure (wordVal 7)
    let b ← (do Demonic.assert (a + wordVal 7 < 2 ^ 64); pure (a + wordVal 7))
    (do Demonic.assert (b + wordVal 7 < 2 ^ 64); pure (b + wordVal 7))) := rfl
