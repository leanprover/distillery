/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Elab/Tactic/VCGen/RuleCache.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

public import Distillery.Tactic.Distill.Shim
public import Lean.Elab.Tactic.Do.VCGen.Split
public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.RuleConstruction
public import Distillery.Tactic.Distill.RuleConstruction
public import Lean.Elab.Tactic.VCGen.LatticeOp
public import Lean.Elab.Tactic.VCGen.Util
import Lean.Meta.Sym.InferType

public section

open Lean Meta Elab Tactic Sym
open Lean.Elab.Tactic.VCGen.SpecAttr
open Lean.Elab.Tactic.VCGen

/-!
`VCGenM`-level cache wrappers around the `SymM` rule constructors in
`VCGen.RuleConstruction`.
-/

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen


/-- The spec rules of the run, keyed by `(proof key, instWP, γ, excessArgs.size)`. -/
initialize specRuleCacheExt :
    SymExtension (Std.HashMap (Name × ExprPtr × ExprPtr × Nat) BackwardRule) ←
  registerSymExtension (pure {})

/--
Cached version of spec rule construction.

Both `Triple`/`⊑ wp` and equality entries go through `tryMkBackwardRuleFromSpec`, which normalizes
an equality spec to `⊑ wp` form using the supplied `wp` metadata before building the rule.

Cache key: `(proof key, instWP, γ, excessArgs.size)`. The unification of the spec's concretization
with `γ` instantiates the spec, for example `?view` in `ofStateRepr fun s => ?view s.dmem`.
-/
public def mkBackwardRuleFromSpecCached (specThm : SpecTheorem) (info : WRPApp) :
    OptionT VCGenM BackwardRule := do
  let γ := ExprPtr.mk info.concretization
  let key := (specThm.proof.key, ExprPtr.mk info.instWP, γ, info.excessArgs.size)
  if let some rule := (← specRuleCacheExt.getState)[key]? then return rule
  let some rule ← Profile.measure (fun _ => "rule construction") <|
      withNewMCtxDepth <| tryMkBackwardRuleFromSpec specThm info |>.run
    | failure
  let rule ← rule.shareCommon
  specRuleCacheExt.modifyState (·.insert key rule)
  return rule

open Lean.Elab.Tactic.Do hiding VCGenM in
/--
Cached version of `mkBackwardRuleForSplit`.

Cache key: `(splitter name, instWP, excessArgs.size)`.
-/
public def mkBackwardRuleForSplitCached (splitInfo : SplitInfo) (info : WRPApp) :
    VCGenM BackwardRule := do
  let key := (splitInfo.splitterName, ExprPtr.mk info.instWP, info.excessArgs.size)
  let s := (← get).wpSplitBackwardRuleCache
  if let some rule := s[key]? then return rule
  let rule ← mkBackwardRuleForSplit splitInfo info
  let rule ← rule.shareCommon
  modify fun st =>
    { st with wpSplitBackwardRuleCache := st.wpSplitBackwardRuleCache.insert key rule }
  return rule

open Lean.Elab.Tactic.Do hiding VCGenM in
/--
Cached version of `mkBackwardRuleForAssertionSplit`.

Cache key: `(splitter name, inPre, inst, numStates)`.
-/
public def mkBackwardRuleForAssertionSplitCached (splitInfo : SplitInfo) (rel : Expr)
    (numStates : Nat) (inPre : Bool) : VCGenM BackwardRule := do
  let key := (splitInfo.splitterName, inPre, ExprPtr.mk (rel.getArg! 1), numStates)
  if let some rule := (← get).assertionSplitBackwardRuleCache[key]? then return rule
  let rule ← mkBackwardRuleForAssertionSplit splitInfo rel numStates inPre
  let rule ← rule.shareCommon
  modify fun st => { st with
    assertionSplitBackwardRuleCache := st.assertionSplitBackwardRuleCache.insert key rule }
  return rule

/--
Cached construction of a lattice-split backward rule for the operator heading `rhs`. On a cache miss
the rewrite and terminal sets are assembled from the built-in seeds and the operator's `@[frameproc]`
contributions (`fp?`); a cache hit skips that work.

Cache key: the `head … cₙ` prefix built from the constant arguments (which the rule bakes in verbatim)
and the argument count (which fixes the schematic operand and state count).
-/
public def mkLatticeOpRuleCached (rhs : Expr) (op : LatticeOp) :
    VCGenM BackwardRule := do
  let key := (ExprPtr.mk (rhs.getAppPrefix op.numConst), rhs.getAppNumArgs)
  if let some rule := (← get).latticeBackwardRuleCache[key]? then return rule
  let rule ← (← mkLatticeOpRule rhs op).shareCommon
  modify fun st => { st with latticeBackwardRuleCache := st.latticeBackwardRuleCache.insert key rule }
  return rule

/--
Cached construction of the backward rule of the `@[vcgen_rintro]` rule `e`. The rule abstracts
the `e.numPremises` premises and matches the conclusion of `e`.

Cache key: the declaration name of `e`.
-/
public def mkBackwardRuleForRIntroCached (e : RIntroEntry) : VCGenM BackwardRule := do
  if let some rule := (← get).rintroBackwardRuleCache[e.declName]? then return rule
  let rule ← (← liftMetaM <| mkBackwardRuleFromDecl e.declName (some e.numPremises)).shareCommon
  modify fun st => { st with rintroBackwardRuleCache := st.rintroBackwardRuleCache.insert e.declName rule }
  return rule


end Distillery.Tactic.Distill
