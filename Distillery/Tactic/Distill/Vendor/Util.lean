/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Elab/Tactic/VCGen/Context.lean` and
`Lean/Elab/Tactic/VCGen/Entails.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

public import Distillery.Tactic.Distill.Shim
public import Lean.Elab.Tactic.VCGen.Entails
public import Lean.Meta.Sym.InferType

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

/-- Unfold `⦃P⦄ x ⦃Q; E⦄` into the underlying entailment `P ⊑ wp x Q E`. -/
public def unfoldRefinement (goal : MVarId) : VCGenM MVarId := do
  let .goals [goal] ← (← refinementIntroRule).applyChecked goal
    | throwError "Failed to unfold the Triple target of {goal}"
  return goal

/--
Reduce a precondition that is the bare top applied to the state arguments introduced by
`le_of_forall_le`, `(⊤ : σ₁ → … → σₙ → Prop) s₁ … sₙ`, to the bare `(⊤ : Prop)`, rewriting `goal`'s
target `pre ⊑ rhs` to `⊤ ⊑ rhs`. A precondition `⌜φ⌝ s₁ … sₙ` becomes `⌜φ⌝` by
`Lean.Order.CompleteLattice.ofProp_apply`. The equation `pre = ⊤` is built on demand by folding
`Lean.Order.top_apply` over the excess arguments and applied with `replaceTargetEq`.

The proof term is built directly with `mkApp`/`mkConst` and instances extracted from `pre`, avoiding
`mkAppM`/instance synthesis (both expensive and unable to unify `max`-of-universe-variable instance
levels in the abstract-monad setting). Returns `none` if `pre` is not the bare top applied to ≥ 1
argument, or its lattice instances are not in the expected `instCompleteLatticePi` shape (the caller
then falls through).
-/
public def reduceTopAppliedPre? (goal : MVarId) (target pre : Expr) : SymM (Option MVarId) := do
  let ofProp := pre.isAppOf ``Lean.Order.CompleteLattice.ofProp
  let numBase := if ofProp then 3 else 2
  unless (ofProp || pre.isAppOf ``Lean.Order.top) && pre.getAppNumArgs > numBase do return none
  let args := pre.getAppArgs
  let some carrier := args[0]? | return none
  let some instTop := args[1]? | return none
  -- `base = @top carrier instTop`, the unapplied lifted top; `pre = base s₁ … sₙ`.
  let base := mkAppN pre.getAppFn (args.extract 0 numBase)
  -- Fold `top_apply` over the excess arguments: `acc : base s₁ … sᵢ = (⊤ : …)`.
  let mut acc := mkApp2 (mkConst ``Eq.refl [← Sym.getLevel carrier]) carrier base
  let mut curTop := base   -- `base s₁ … sᵢ`, the LHS of `acc`
  let mut curBare := base  -- `(⊤ : …)`, the RHS of `acc`
  let mut curTy := carrier
  let mut curCL := instTop
  for x in args.extract numBase args.size do
    let .forallE _ σ τ _ ← instantiateMVarsIfMVarAppS curTy | return none
    if τ.hasLooseBVars then return none
    unless curCL.isAppOf ``Lean.Order.instCompleteLatticePi do return none
    let .lam _ _ τCL _ := curCL.appArg! | return none
    let uσ ← Sym.getLevel σ
    let uτ ← Sym.getLevel τ
    -- `tfa : (⊤ : σ → τ) x = (⊤ : τ)`
    let tfa ← if ofProp then
        -- `tfa : (⌜φ⌝ : σ → τ) x = (⌜φ⌝ : τ)`
        pure <| mkApp5 (mkConst ``Lean.Order.CompleteLattice.ofProp_apply
          [← decLevel uτ, ← decLevel uσ]) σ τ τCL args[2]! x
      else pure <| mkApp4 (mkConst ``Lean.Order.top_apply [← decLevel uσ, ← decLevel uτ]) σ τ τCL x
    let some (_, _, newBare) := (← Sym.inferType tfa).eq? | return none
    -- `cf : curTop x = curBare x` (congrFun acc x), then `acc : curTop x = newBare`.
    let cf := mkApp6 (mkConst ``congrFun [uσ, uτ]) σ (.lam `x σ τ .default) curTop curBare acc x
    acc := mkApp6 (mkConst ``Eq.trans [uτ]) τ (mkApp curTop x) (mkApp curBare x) newBare cf tfa
    curTop := mkApp curTop x
    curBare := newBare
    curTy := τ
    curCL := τCL
  -- `acc : pre = (⊤ : Prop)`; lift through `· ⊑ rhs` and replace the target.
  let relArgs := target.getAppArgs
  let some α := relArgs[0]? | return none
  let some inst := relArgs[1]? | return none
  let some rhs := relArgs[3]? | return none
  let uα ← Sym.getLevel α
  -- `f := (· ⊑ rhs) : α → Prop`
  let f := Expr.lam `p α (mkApp4 target.getAppFn α inst (.bvar 0) rhs) .default
  let eqProof := mkApp6 (mkConst ``congrArg [uα, .succ .zero]) α (mkSort .zero) pre curBare f acc
  let newTarget := mkApp4 target.getAppFn α inst curBare rhs
  return some (← goal.replaceTargetEq newTarget eqProof)

end Distillery.Tactic.Distill
