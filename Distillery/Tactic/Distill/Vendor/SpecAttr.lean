/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Elab/Tactic/Do/Attr.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Sebastian Graf
-/
module

public import Lean.Elab.Tactic.VCGen.Context
public import Distillery.Refinement

public section

open Lean Meta Sym Sym.Internal
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen Lean.Elab.Tactic.VCGen.SpecAttr

/--
Normalises a specification proof so its conclusion is in `pre ⊑ wp …` form.

- Returns `some` for `Triple` proofs (rewriting via `Triple.hwp`) and proofs already in
  `pre ⊑ wp …` form (passed through unchanged).
- Returns `none` if `type` is neither shape; callers should `throwError`.
-/
def refinementToWrpProof? (proof type : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnfR type
  if type.isAppOfArity ``Distillery.Refinement 23 then
    -- Build the `Triple.le_wp` projection application explicitly from the `Triple` type's own
    -- arguments rather than via `mkAppM`. `mkAppM` would re-synthesise the instance arguments
    -- (`Monad m`, `MonadicWP m …`), which fails for transformer specs whose monad is a partially
    -- applied transformer with still-unassigned parameters (e.g. `ExceptT ?ε ?m` in
    -- `Spec.monadLift_ExceptT`): synthesis of `Monad (ExceptT ?ε ?m)` is attempted before the
    -- caller has unified the spec's program against the goal. Reusing the type's arguments keeps
    -- those instance metavariables shared with the proof, so no premature synthesis happens.
    let lvls := type.getAppFn.constLevels!
    let proof := mkAppN (.const ``Distillery.Refinement.le_wrp lvls) (type.getAppArgs.push proof)
    let type ← instantiateMVars (← inferType proof)
    return some (proof, type)
  else if type.isAppOfArity ``PartialOrder.rel 4 then
    return some (proof, type)
  else
    return none

/-- The application-argument index of `declName`'s program parameter `x`, read from its signature. -/
def progArgIdx? (declName : Name) : MetaM (Option Nat) := do
  forallTelescope (← getAsyncConstInfo declName).toConstantVal.type fun xs _ => do
    for i in [0:xs.size] do
      if (← xs[i]!.fvarId!.getUserName) == `c then
        return some i
    return none

/--
Selects the program a spec conclusion is keyed on: the program of a `Triple`, or the program inside
the `wp` on the RHS of a `pre ⊑ wp …` entailment. Returns `none` if `type` is neither shape — e.g. a
bare `lhs ⊑ rhs` whose RHS is not a `wp` application (an invariant entailment such as
`(I n h).inv … ⊑ Q n r.2`, which can appear as an ordinary hypothesis but is not a spec). Callers use
`none` to skip such non-spec hypotheses instead of failing.
-/
def selectProg (type : Expr) : MetaM (Option Expr) := do
  if type.getAppFn.isConstOf ``Distillery.Refinement then
    let some idx ← progArgIdx? ``Distillery.Refinement | return none
    return type.getAppArgs[idx]?
  match_expr type with
  | PartialOrder.rel _α _inst _pre rhs =>
    if rhs.getAppFn.isConstOf ``Distillery.wrp then
      let some idx ← progArgIdx? ``Distillery.wrp | return none
      return rhs.getAppArgs[idx]?
    return none
  | _ => return none

/--
Builds a `Sym.Pattern` keyed on the program selected by `selectProg` from a spec conclusion.
The conclusion is assumed to already be a valid spec shape (checked by the caller via `selectProg`);
a non-spec shape reaching here is a logic error and throws.
-/
def mkSpecPatternFromExpr (expr : Expr)
    (levelParams : List Name := []) : MetaM Sym.Pattern := do
  let (pattern, _) ← Sym.mkPatternFromExprWithKey expr levelParams fun type => do
    let some prog ← selectProg type
      | throwError "unexpected kind of spec theorem; expected `Refinement` or `⊑ wrp`{indentExpr type}"
    return (prog, ())
  return eraseUnusedVarsFromPattern pattern

def mkSpecTheorem (type : Expr) (proof : SpecProof) (prio : Nat) : MetaM (Option SpecTheorem) := do
  let (levelParams, expr) ← proof.getProof
  let type ← instantiateMVars type
  let (_, _, type) ← forallMetaTelescope type
  -- Reduce reducible abbreviations so a proof whose type is an abbreviation like
  -- `abbrev s := ⦃P⦄ prog ⦃Q⦄` is recognized as a triple spec.
  let type ← whnfR type
  let some _ ← selectProg type | return none
  let pattern ← mkSpecPatternFromExpr expr levelParams
  return some { pattern, proof, kind := .triple, priority := prio, conjunctivePre := true }

def mkSpecTheoremFromConst (declName : Name) (prio : Nat := eval_prio default) : MetaM (Option SpecTheorem) := do
  let info := (← getAsyncConstInfo declName).toConstantVal
  mkSpecTheorem info.type (.global declName) prio

def mkSpecTheoremFromLocal (fvar : FVarId) (prio : Nat := eval_prio default) : MetaM (Option SpecTheorem) := do
  let some decl ← fvar.findDecl? | throwError "invalid 'distill', local declaration {fvar.name} not found"
  mkSpecTheorem decl.type (.local fvar) prio

def mkSpecTheoremFromStx (ref : Syntax) (proof : Expr) (prio : Nat := eval_prio default) : MetaM (Option SpecTheorem) := do
  let type ← inferType proof
  mkSpecTheorem type (.stx (← mkFreshId) ref proof) prio

end Distillery.Tactic.Distill
