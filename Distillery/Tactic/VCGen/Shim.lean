import Lean.Elab.Tactic.VCGen.Context
import Lean.Elab.Tactic.VCGen.Util
import Lean.Meta.Sym.AlphaShareBuilder
import Lean.Meta.Sym.InstantiateS
import Distillery.Refinement
import Distillery.Tactic.VCGen.WRPApp

/-!
# The `wrp` counterparts of the `vcgen` lemmas and helpers

The translation table substitutes each `vcgen` lemma by the lemma here with the same name stem.
Each lemma takes the 17 arguments of `wrp` before `c`, then `a`, then the arguments that its `wp`
counterpart takes after the program type prefix.

The `@[distill]` attribute keys a spec `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` or `pre ⊑ wrp γ c a Q E` on its
concrete program `c`. `instantiateSpec` and `refinementToWrpProof?` are the counterparts of core's
`SpecTheorem.instantiate` and `tripleToWpProof?`: when a rule is built from a spec, they bring a
`Refinement` into the form `pre ⊑ wrp …` by its field `le_wrp`.
-/

open Lean Meta Sym Sym.Internal Std.WP Lean.Order Distillery

namespace Distillery

universe u w w' u₁ u₂ u₃ u₄

section
variable {CProg : Type u₁} {AProg : Type u₂} {CVal : Type u₃} {AVal : Type u₄}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred CEPosts AEPosts ERels]
  {γ : Concretization CPred APred} {a : AProg}

theorem wrp_mono_post_le (x : CProg) (post post' : CVal → AVal → CPred) (eposts : ERels)
    (h : post ⊑ post') {pre : CPred} (h' : pre ⊑ wrp γ x a post eposts) :
    pre ⊑ wrp γ x a post' eposts :=
  PartialOrder.rel_trans h' (wrp_mono_post h)

theorem wrp_mono_erel_le (x : CProg) (post : CVal → AVal → CPred) (eposts eposts' : ERels)
    (h : eposts ⊑ eposts') {pre : CPred} (h' : pre ⊑ wrp γ x a post eposts) :
    pre ⊑ wrp γ x a post eposts' :=
  PartialOrder.rel_trans h' (wrp_mono_erel h)

theorem wrp_mono_bot_le (x : CProg) (post : CVal → AVal → CPred) (eposts : ERels) {pre : CPred}
    (h : pre ⊑ wrp γ x a post ⊥) : pre ⊑ wrp γ x a post eposts :=
  wrp_mono_erel_le x post ⊥ eposts (bot_le eposts) h

theorem wrp_le_wrp_of_eq {x y : CProg} (h : x = y) (post : CVal → AVal → CPred)
    (eposts : ERels) : wrp γ y a post eposts ⊑ wrp γ x a post eposts := by
  subst h; exact PartialOrder.rel_refl

end

end Distillery

namespace Distillery.Tactic.VCGen

open Lean.Elab.Tactic.VCGen Lean.Elab.Tactic.VCGen.SpecAttr

universe u

theorem le_exists_of_le {α : Sort u} {pre : Prop} {p : α → Prop} (x : α) (h : pre ⊑ p x) :
    pre ⊑ Exists p :=
  fun hp => ⟨x, h hp⟩

theorem le_of_holds {pre q : Prop} (h : q) : pre ⊑ q :=
  fun _ => h

/-- Unfold `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` into the underlying entailment `P ⊑ wrp γ c a Q E`. -/
def unfoldRefinement (goal : MVarId) : VCGenM MVarId := do
  let rule ← mkBackwardRuleFromDecl ``Distillery.Refinement.intro
  let .goals [goal] ← rule.apply goal
    | throwError "Failed to unfold the Refinement target of {goal}"
  return goal

/-- Replace the abstract program of the goal `pre ⊑ wrp γ c a Q E s₁ … sₙ` by `b`. -/
def setAbs (goal : MVarId) (info : WRPApp) (b : Expr) : VCGenM MVarId := do
  let_expr PartialOrder.rel α inst pre _ := ← goal.getType
    | throwError "setAbs: the goal is not an entailment"
  let rhs ← mkAppNS info.head (info.args.set! 19 b ++ info.excessArgs)
  let target ← mkAppNS (← goal.getType).getAppFn #[α, inst, pre, rhs]
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon target) (← goal.getTag)
  goal.assign g
  return g.mvarId!

/-- The cell of a table slot `Table.get tbl k` at a closed key `k`. A table under construction is
a chain `(k₁, b₁) :: … :: ?rest` that ends in a natural metavariable: the cell of a key with an
entry, else a fresh cell `?b` of the current context, appended as `?rest := (k, ?b) :: ?rest'`.
The declaration of the table comes with a fresh cell, so that the caller can check that the
synthesized cell uses only that context. `none` when the key is open, the slot is not a table
under construction, or the key has no entry and the chain ends in no metavariable. -/
def tableCell (get : Expr) : VCGenM (Option (Option MetavarDecl × Expr)) := do
  let args := get.getAppArgs
  let κ := args[0]!
  let β := args[1]!
  let k := args[5]!
  if k.hasFVar || k.hasMVar then return none
  let mut tbl ← instantiateMVarsS args[4]!
  repeat
    if let .mvar m := tbl then
      unless (← m.getKind) matches .natural do return none
      let decl ← m.getDecl
      let b ← shareCommon (← mkFreshExprMVar β)
      let rest ← shareCommon (← withLCtx decl.lctx decl.localInstances (mkFreshExprMVar decl.type))
      let prodTy ← mkAppNS (← mkConstS ``Prod [0, 0]) #[κ, β]
      let entry ← mkAppNS (← mkConstS ``Prod.mk [0, 0]) #[κ, β, k, b]
      m.assign (← mkAppNS (← mkConstS ``List.cons [0]) #[prodTy, entry, rest])
      return some (decl, b)
    let_expr List.cons _ entry rest := tbl | return none
    let_expr Prod.mk _ _ k' b := entry | return none
    if k' == k then return some (none, b)
    tbl := rest
  return none

/-- The concrete program of a spec conclusion `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` or `pre ⊑ wrp γ c a Q E`. -/
def selectProg (type : Expr) : MetaM (Option Expr) := do
  if type.getAppFn.isConstOf ``Distillery.Refinement then
    return type.getAppArgs[13]?
  match_expr type with
  | PartialOrder.rel _α _inst _pre rhs =>
    if rhs.getAppFn.isConstOf ``Distillery.wrp then
      return rhs.getAppArgs[WRPApp.progIdx]?
    return none
  | _ => return none

def mkSpecPatternFromExpr (expr : Expr) (levelParams : List Name := []) : MetaM Sym.Pattern := do
  let (pattern, _) ← Sym.mkPatternFromExprWithKey expr levelParams fun type => do
    let some prog ← selectProg type
      | throwError "unexpected kind of spec theorem; expected `Refinement` or `⊑ wrp`{indentExpr type}"
    return (prog, ())
  return eraseUnusedVarsFromPattern pattern

def mkSpecTheorem (type : Expr) (proof : SpecProof) (prio : Nat) : MetaM (Option SpecTheorem) := do
  let (levelParams, expr) ← proof.getProof
  let type ← instantiateMVars type
  let (_, _, type) ← forallMetaTelescope type
  let type ← whnfR type
  let some _ ← selectProg type | return none
  let pattern ← mkSpecPatternFromExpr expr levelParams
  return some { pattern, proof, kind := .triple, priority := prio, conjunctivePre := true }

def mkSpecTheoremFromConst (declName : Name) (prio : Nat := eval_prio default) :
    MetaM (Option SpecTheorem) := do
  let info := (← getAsyncConstInfo declName).toConstantVal
  mkSpecTheorem info.type (.global declName) prio

def mkSpecTheoremFromLocal (fvar : FVarId) (prio : Nat := eval_prio default) :
    MetaM (Option SpecTheorem) := do
  let some decl ← fvar.findDecl? | throwError "invalid 'distill', local declaration {fvar.name} not found"
  mkSpecTheorem decl.type (.local fvar) prio

def mkSpecTheoremFromStx (ref : Syntax) (proof : Expr) (prio : Nat := eval_prio default) :
    MetaM (Option SpecTheorem) := do
  let type ← inferType proof
  mkSpecTheorem type (.stx (← mkFreshId) ref proof) prio

def refinementToWrpProof? (proof type : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnfR type
  if type.isAppOfArity ``Distillery.Refinement 23 then
    let lvls := type.getAppFn.constLevels!
    let proof := mkAppN (.const ``Distillery.Refinement.le_wrp lvls) (type.getAppArgs.push proof)
    let type ← instantiateMVars (← inferType proof)
    return some (proof, type)
  else if type.isAppOfArity ``PartialOrder.rel 4 then
    return some (proof, type)
  else
    return none

def instantiateSpec (specThm : SpecTheorem) :
    MetaM (Array Expr × Array BinderInfo × Expr × Expr) := do
  let (xs, bs, prf, type) ← specThm.proof.instantiate
  let .simp etaArgs := specThm.kind
    | do
      let some (prf, type) ← refinementToWrpProof? prf type
        | throwError "expected `Refinement` or `⊑ wrp` specification, got{indentExpr type}"
      return (xs, bs, prf, type)
  if etaArgs == 0 then return (xs, bs, prf, type)
  let_expr Eq eqα _lhs _rhs := type | return (xs, bs, prf, type)
  let (extraXs, extraBs, _) ← withReducible <| forallMetaBoundedTelescope eqα etaArgs
  let prf ← extraXs.foldlM (init := prf) Meta.mkCongrFun
  let type ← inferType prf
  return (xs ++ extraXs, bs ++ extraBs, prf, type)

initialize distillSpecExt : SpecExtension ← registerSimpleScopedEnvExtension { mkSpecExt with name := `distillSpecMap }

initialize registerBuiltinAttribute {
  name := `distill
  descr := "a `Refinement` or `pre ⊑ wrp …` spec for the distill fork of vcgen"
  add := fun declName stx kind => do
    let prio ← getAttrParamOptPrio stx[1]
    let some thm ← MetaM.run' do mkSpecTheoremFromConst declName prio
      | throwError "invalid 'distill', expected `Refinement` or `⊑ wrp`"
    distillSpecExt.add thm kind
}

/-- The `@[distill]` database in scope. -/
def getDistillSpecTheorems : CoreM SpecTheorems :=
  return distillSpecExt.getState (← getEnv)

end Distillery.Tactic.VCGen
