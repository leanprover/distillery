module

public import Distillery.Tactic.Distill.Shim
public import Distillery.PureRefinement.Basic
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.MaxFVar

/-!
# The introduction of hypotheses

`substLiftedEq` rewrites the target with a lifted equation `h : x = t`.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

/-- Rewrite `x` to `t` in the target `G` of `goal` by `h : x = t`, if `G` mentions `x` and not `h`. -/
def substLiftedEq (goal : MVarId) (x : FVarId) (t : Expr) (h : FVarId) : VCGenM MVarId :=
    goal.withContext do
  let G ← goal.getType
  let some maxFVarId ← getMaxFVar? G | return goal
  let decl ← x.getDecl
  if (← maxFVarId.getDecl).index < decl.index then return goal
  let xe ← mkFVarS x
  let body ← abstractFVarsRange G 0 #[xe, ← mkFVarS h, xe]
  unless body.looseBVarRange == 1 do return goal
  let u ← Sym.getLevel decl.type
  let motive ← mkLambdaS decl.userName .default decl.type body
  let k ← shareCommon (← mkFreshExprSyntheticOpaqueMVar (← instantiateRevBetaS body #[t]))
  let kPrf := mkLambda `h .default (← h.getType) k
  goal.assign (mkApp6 (mkConst ``Lean.Sym.imp_subst [u]) decl.type xe t motive kPrf (mkFVar h))
  trace[Elab.Tactic.Do.vcgen] "subst: {xe} := {t}"
  return k.mvarId!

/-- `e` with its assigned metavariables instantiated and without metadata. -/
def eraseMData (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => return .done e.consumeMData)

/-- Erase the metadata of the values of the metavariables in the type of `mv`. The elaborator of a pattern
such as `((i, s) : BitVec 64 × Nat)` leaves metadata in the type that it assigns to a loop variable. -/
def eraseMDataOfType (mv : MVarId) : MetaM Unit := do
  for m in ((← mv.getDecl).type.collectMVars {}).result do
    if let some val ← getExprMVarAssignment? m then
      m.assign (← eraseMData val)

/-- Fail for the invariant hole `mv` with number `n`, whose alternative is missing or does not elaborate. -/
def missingInvariant (ctx : VCGen.Context) (n : Nat) (mv : MVarId) : VCGenM Unit := mv.withContext do
  if ctx.invariantAlts.contains n then throwAbortTactic
  throwError "distill: the `invariants` section has no invariant `inv{n}` of type{indentExpr (← mv.getType)}"

end Distillery.Tactic.Distill
