/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Elab/Tactic/VCGen/Context.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

public import Distillery.Tactic.Distill.Shim

public section

open Lean Meta Sym Sym.Internal
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen Lean.Elab.Tactic.VCGen.SpecAttr

/-- Walk `goal`'s local context from `scope.nextDeclIdx` onward, registering any
spec-shaped hypotheses as local specs, and the `PureRefinement` hypotheses as entries of
`scope.pureEnv`. Advances `nextDeclIdx` to the current
context size so siblings share work. -/
public def Scope.collectLocalSpecs (scope : Scope) (goal : MVarId) : VCGenM Scope :=
  goal.withContext do
    let lctx ← getLCtx
    if scope.nextDeclIdx == lctx.decls.size then return scope
    let scope ← lctx.foldlM (init := scope) (start := scope.nextDeclIdx) fun scope decl => do
      if decl.isImplementationDetail then return scope
      let scope := { scope with pureEnv := ← scope.pureEnv.insertLocal scope decl }
      try
        if let some thm ← mkSpecTheoremFromLocal decl.fvarId (eval_prio low) then
          return { scope with specs := scope.specs.insert thm }
      catch _ => pure ()
      return scope
    return { scope with nextDeclIdx := lctx.decls.size }

end Distillery.Tactic.Distill
