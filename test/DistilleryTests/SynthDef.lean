import DistilleryTests.DistillUnfold
import Distillery.Tactic.Distill.Command

/-!
# The `synth_def` command and its macros `distill_def` and `sym_simp_def`

Each command defines a constant by a tactic block that assigns a hole, with the theorem `.synth_spec`, by
`distill`, `sym_simp_synth` and two tactics. The errors: open goal, unassigned hole, non-equation.
The declarations of `distill_def` and `sym_simp_def` start at the macro call and select the name in it.
`distill_def` registers `.synth_spec` as a `distill` spec. A failed `distill_def` reports only the
error of its `distill` run.
-/

open Std.WP Lean.Order Distillery WordAbsEngine DistillUnfold

namespace SynthDef

distill_def chainA3 : Demonic Int from ⦃(⊤ : Prop)⦄ (chainC 7 3) ⪯[γw] chainA3 ⦃(⌜FunRel wordVal · ·⌝)⦄
  using [chainC]

example : ⦃(⊤ : Prop)⦄ (chainC 7 3) ⪯[γw] chainA3 ⦃(⌜FunRel wordVal · ·⌝)⦄ := chainA3.synth_spec

example : chainA3 = chainA 7 3 := rfl

/-- Each addition reads the output of the previous one. -/
def prog : Id UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)

distill_def progA : Demonic Int from ⦃(⊤ : Prop)⦄ prog ⪯[γw] progA ⦃(⌜FunRel wordVal · ·⌝)⦄
  using [prog]

example : progA = (do
    let a ← (do Demonic.assert True; pure (wordVal 7))
    let b ← (do Demonic.assert (a + wordVal 7 < 2 ^ 64); pure (a + wordVal 7))
    (do Demonic.assert (b + wordVal 7 < 2 ^ 64); pure (b + wordVal 7))) := rfl

sym_simp_def progS : Id UInt64 from prog using [prog]

/-- info: [(18, 18, 12), (18, 18, 12), (36, 36, 13), (36, 36, 13)] -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM (List (Nat × Nat × Nat)) from do
  let names := [``chainA3, ``chainA3.synth_spec, ``progS, ``progS.synth_spec]
  names.mapM fun n => return ((← Lean.findDeclarationRanges? n).map fun r =>
    (r.range.pos.line, r.selectionRange.pos.line, r.selectionRange.pos.column)).getD (0, 0, 0)

/-- info: [true, false] -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM (List Bool) from do
  let specs := (Distillery.Tactic.Distill.distillSpecExt.getState (← Lean.getEnv)).specs.values
  return [`SynthDef.chainA3.synth_spec, `SynthDef.progS.synth_spec].map fun n =>
    specs.any fun s => match s.proof with | .global m => m == n | _ => false

-- The `distill` run leaves the verification condition `∀ ec ea, ec = ea → ec ≤ ea` of `throw3`,
-- and the second tactic closes it.
@[distill] theorem throw3 (ea : Nat) {Q : Nat → Nat → Prop} :
    ⦃(3 = ea : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id]
      (MonadExceptOf.throw ea : Except Nat Nat) ⦃Q; fun ec ea => ec = ea⦄ :=
  ⟨RefSpec.throw_Except 3 ea⟩

synth_def thrower : Except Nat Nat from
  ⦃(⊤ : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id] thrower
    ⦃(⌜· = ·⌝); fun ec ea => ec ≤ ea⦄
  by distill []
     all_goals grind

example : thrower = (MonadExceptOf.throw 3 : Except Nat Nat) := rfl

/--
error: synth_def: unsolved goals:
case vc1
cv✝ av✝ : Nat
a✝ : cv✝ = av✝
⊢ av✝ ≤ av✝
-/
#guard_msgs in
synth_def throwerOpen : Except Nat Nat from
  ⦃(⊤ : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id] throwerOpen
    ⦃(⌜· = ·⌝); fun ec ea => ec ≤ ea⦄
  by distill []

/--
error: synth_def: unsolved goals:
case vc1
cv✝ av✝ : Nat
a✝ : cv✝ = av✝
⊢ av✝ ≤ av✝
-/
#guard_msgs in
distill_def throwerOpen' : Except Nat Nat from
  ⦃(⊤ : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id] throwerOpen'
    ⦃(⌜· = ·⌝); fun ec ea => ec ≤ ea⦄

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
