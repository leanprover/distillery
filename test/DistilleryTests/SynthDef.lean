import DistilleryTests.DistillUnfold
import Distillery.Tactic.VCGen.Command

/-!
# The `synth_def` command

Each command defines a constant by a tactic block that assigns a hole, with the theorem `.synth_spec`, by
`distill`, `sym_simp_synth` and two tactics. The errors: open goal, unassigned hole, non-equation.
-/

open Std.WP Lean.Order Distillery WordAbsEngine DistillUnfold

namespace SynthDef

synth_def chainA3 : Demonic Int from ⦃(⊤ : Prop)⦄ (chainC 7 3) ⪯[γw] chainA3 ⦃(⌜FunRel wordVal · ·⌝)⦄
  by distill [chainC]

example : ⦃(⊤ : Prop)⦄ (chainC 7 3) ⪯[γw] chainA3 ⦃(⌜FunRel wordVal · ·⌝)⦄ := chainA3.synth_spec

example : chainA3 = chainA 7 3 := rfl

/-- Each addition reads the output of the previous one. -/
def prog : Id UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)

synth_def progA : Demonic Int from ⦃(⊤ : Prop)⦄ prog ⪯[γw] progA ⦃(⌜FunRel wordVal · ·⌝)⦄
  by distill [prog]

example : progA = (do
    let a ← (do Demonic.assert True; pure (wordVal 7))
    let b ← (do Demonic.assert (a + wordVal 7 < 2 ^ 64); pure (a + wordVal 7))
    (do Demonic.assert (b + wordVal 7 < 2 ^ 64); pure (b + wordVal 7))) := rfl

synth_def progS : Id UInt64 from prog = progS by sym_simp_synth [prog]

/-- info: [15, 15, 33, 33] -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM (List Nat) from do
  let names := [``chainA3, ``chainA3.synth_spec, ``progS, ``progS.synth_spec]
  names.mapM fun n => return ((← Lean.findDeclarationRanges? n).map (·.range.pos.line)).getD 0

-- The `distill` run leaves the verification condition `∀ ec ea, ec = ea → ec ≤ ea` of `throw3`,
-- and the second tactic closes it.
@[distill] theorem throw3 (ea : Nat) {Q : Nat → Nat → Prop} :
    ⦃(3 = ea : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id Prop]
      (MonadExceptOf.throw ea : Except Nat Nat) ⦃Q; fun ec ea => ec = ea⦄ :=
  ⟨wrp_throw_Except 3 ea⟩

synth_def thrower : Except Nat Nat from
  ⦃(⊤ : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id Prop] thrower
    ⦃(⌜· = ·⌝); fun ec ea => ec ≤ ea⦄
  by distill []
     all_goals grind

example : thrower = (MonadExceptOf.throw 3 : Except Nat Nat) := rfl

/--
error: synth_def: unsolved goals:
case vc1
cv✝ av✝ : Nat
⊢ av✝ ≤ av✝
-/
#guard_msgs in
synth_def throwerOpen : Except Nat Nat from
  ⦃(⊤ : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id Prop] throwerOpen
    ⦃(⌜· = ·⌝); fun ec ea => ec ≤ ea⦄
  by distill []

/-- error: synth_def: the tactic block does not assign `unassigned` -/
#guard_msgs in
synth_def unassigned : Nat from True by trivial

/--
error: sym_simp_synth: the goal is not an equation `c = ?a`:
  2 ≤ 3
-/
#guard_msgs in
synth_def notEq : Nat from 2 ≤ 3 by sym_simp_synth

/--
error: sym_simp_synth: the right-hand side of the goal is not a hole:
  3
-/
#guard_msgs in
synth_def notHole : Nat from notHole + 0 = 3 by sym_simp_synth

end SynthDef
