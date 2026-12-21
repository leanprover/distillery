import Lean.Elab.Tactic.VCGen.Context
import Lean.Elab.Tactic.VCGen.Util
import Lean.Meta.Sym.AlphaShareBuilder
import Lean.Meta.Sym.InstantiateS
import Distillery.Refinement
import Distillery.Tactic.Distill.WRPApp
import Distillery.Tactic.Distill.PureRefinement

/-!
# The `wrp` counterparts of the `vcgen` lemmas and helpers

The translation table substitutes each `vcgen` lemma by the lemma here with the same name stem.
Each lemma takes the 17 arguments of `wrp` before `c`, then `a`, then the arguments that its `wp`
counterpart takes after the program type prefix.

The `@[distill]` attribute keys a spec `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` or `pre ⊑ wrp γ c a Q E` on its
concrete program `c`. `refinementToWrpProof?` is the counterpart of core's `tripleToWpProof?`: the
translated `SpecTheorem.instantiate` calls it to bring a `Refinement` into the form `pre ⊑ wrp …`
by its field `le_wrp`.

`Scope` extends core's `Scope` and replaces it in the translated modules. A work item carries one
`Scope`: its `specs` serve the `wrp` goals, its field `core` is the scope of the `wp` goals for
core's `solve`, and its field `pureEnv` is the environment of the value solver. At the place where
core's `solve` collects local specs, `Scope.collectLocalSpecs` turns a local `Refinement` or
`pre ⊑ wrp …` hypothesis into a spec, and the `PureRefinement` hypotheses into entries.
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
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]
  {γ : Concretization CPred APred} {a : AProg}

theorem wrp_mono_post_le (x : CProg) (post post' : CVal → AVal → CPred) (eposts : ERels)
    (h : post ⊑ post') {pre : CPred} (h' : pre ⊑ wrp γ x a post eposts) :
    pre ⊑ wrp γ x a post' eposts :=
  PartialOrder.rel_trans h' (wrp_mono_post h)

theorem wrp_mono_erel_le (x : CProg) (post : CVal → AVal → CPred) (eposts eposts' : ERels)
    (h : eposts ⊑ eposts') {pre : CPred} (h' : pre ⊑ wrp γ x a post eposts) :
    pre ⊑ wrp γ x a post eposts' :=
  PartialOrder.rel_trans h' (wrp_mono_epost h)

theorem wrp_mono_bot_le (x : CProg) (post : CVal → AVal → CPred) (eposts : ERels) {pre : CPred}
    (h : pre ⊑ wrp γ x a post ⊥) : pre ⊑ wrp γ x a post eposts :=
  wrp_mono_erel_le x post ⊥ eposts (bot_le eposts) h

theorem wrp_le_wrp_of_eq {x y : CProg} (h : x = y) (post : CVal → AVal → CPred)
    (eposts : ERels) : wrp γ y a post eposts ⊑ wrp γ x a post eposts := by
  subst h; exact PartialOrder.rel_refl

end

end Distillery

namespace Distillery.Tactic.Distill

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

/-- The scope of a work item. The fields of core's `Scope` serve the `wrp` goals, and `specs` holds
the `@[distill]` specs and the local `Refinement` and `pre ⊑ wrp …` specs. -/
structure Scope extends Lean.Elab.Tactic.VCGen.Scope where
  /-- The scope of the `wp` goals, for core's `solve`. -/
  core : Lean.Elab.Tactic.VCGen.Scope
  /-- The environment of the value solver. -/
  pureEnv : PureEnv := {}
  deriving Inhabited

/-- Walk `goal`'s local context from `scope.nextDeclIdx` onward, as core's
`Scope.collectLocalSpecs`. A `Refinement` or `pre ⊑ wrp …` hypothesis becomes a local spec at the
priority `low`, and the `PureRefinement` entries of a hypothesis go to `scope.pureEnv`. Advances
`nextDeclIdx` to the current context size so siblings share work. -/
def Scope.collectLocalSpecs (scope : Scope) (goal : MVarId) : VCGenM Scope :=
  goal.withContext do
    let lctx ← getLCtx
    if scope.nextDeclIdx == lctx.decls.size then return scope
    let scope ← lctx.foldlM (init := scope) (start := scope.nextDeclIdx) fun scope decl => do
      if decl.isImplementationDetail then return scope
      let scope := { scope with pureEnv := ← scope.pureEnv.insertLocal decl }
      try
        if let some thm ← mkSpecTheoremFromLocal decl.fvarId (eval_prio low) then
          return { scope with specs := scope.specs.insert thm }
      catch _ => pure ()
      return scope
    return { scope with nextDeclIdx := lctx.decls.size }

end Distillery.Tactic.Distill
