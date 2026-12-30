module

public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Util
public import Lean.Meta.Sym.AlphaShareBuilder
public import Lean.Meta.Sym.InstantiateS
public import Distillery.Refinement
public import Distillery.Tactic.Distill.Vendor.SpecAttr
public import Distillery.Tactic.Distill.WRPApp
public import Distillery.Tactic.Distill.PureRefinement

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

public section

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

/-- The backward rule for `Refinement.intro`, which `unfoldRefinement` applies. -/
initialize refinementIntroRuleExt : SymExtension (Option BackwardRule) ← registerSymExtension (pure none)

/-- The rule of `refinementIntroRuleExt`, built once for each run. -/
def refinementIntroRule : SymM BackwardRule := do
  if let some rule ← refinementIntroRuleExt.getState then return rule
  let rule ← mkBackwardRuleFromDecl ``Distillery.Refinement.intro
  refinementIntroRuleExt.modifyState fun _ => some rule
  return rule

/-- `true` iff the target of `goal` is `pre ⊑ wp …`, which `vcgen`'s own `solve` decomposes. -/
def isWPGoal (goal : MVarId) : MetaM Bool := do
  let_expr PartialOrder.rel _ _ _ rhs := (← goal.getType).consumeMData | return false
  return (Lean.Elab.Tactic.VCGen.isWPApp? rhs).isSome

/-- Replace the abstract program of the goal `pre ⊑ wrp γ c a Q E s₁ … sₙ` by `b`. -/
def setAbs (goal : MVarId) (info : WRPApp) (b : Expr) : VCGenM MVarId := do
  let_expr PartialOrder.rel α inst pre _ := ← goal.getType
    | throwError "setAbs: the goal is not an entailment"
  let rhs ← mkAppNS info.head (info.args.set! 19 b ++ info.excessArgs)
  let target ← mkAppNS (← goal.getType).getAppFn #[α, inst, pre, rhs]
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon target) (← goal.getTag)
  goal.assign g
  return g.mvarId!

initialize distillSpecExt : SpecExtension ← registerSimpleScopedEnvExtension { mkSpecExt with name := `distillSpecMap }

initialize registerBuiltinAttribute {
  name := `distill
  descr := "a `Refinement` or `pre ⊑ wrp …` spec, an equation or a definition for the distill fork of vcgen"
  applicationTime := .afterCompilation
  add := fun declName stx kind => do
    let prio ← getAttrParamOptPrio stx[1]
    MetaM.run' do
      if let some thm ← mkSpecTheoremFromConst declName prio then
        distillSpecExt.add thm kind
      else try
        distillSpecExt.addSimpSpecTheoremsFromConst declName prio kind
      catch _ =>
        throwError "invalid 'distill', expected `Refinement`, `⊑ wrp`, an equation or a definition"
}

/-- The `@[distill]` database in scope. -/
def getDistillSpecTheorems : CoreM SpecTheorems :=
  return distillSpecExt.getState (← getEnv)

/-- The abstract side of a join point: the abstract join point `abs`, and for each join parameter the
abstract type and the relation of its entry, or `none` for a `PUnit` parameter, which `abs` takes as it
is. -/
structure AbsJoinPoint where
  abs : Expr
  params : Array (Option (Expr × Expr))
  deriving Inhabited

/-- The scope of a work item. The fields of core's `Scope` serve the `wrp` goals, and `specs` holds
the `@[distill]` specs and the local `Refinement` and `pre ⊑ wrp …` specs. -/
structure Scope extends Lean.Elab.Tactic.VCGen.Scope where
  /-- The scope of the `wp` goals, for core's `solve`. `Scope.toCore` gives it the facts of the local
  context. -/
  core : Lean.Elab.Tactic.VCGen.Scope
  /-- The environment of the value solver. -/
  pureEnv : PureEnv := {}
  /-- The hypotheses `h : t = x` on a local `x`, stored as `x ↦ (t, h)`. -/
  symmEqs : FVarIdMap (Expr × FVarId) := {}
  /-- The abstract side of the join points of `joinPoints`. -/
  absJoinPoints : FVarIdMap AbsJoinPoint := {}
  deriving Inhabited

instance : Coe Scope Lean.Elab.Tactic.VCGen.Scope := ⟨Scope.toScope⟩

/-- The scope of a `wp` goal: `scope.core` with the equations `h : x = t` and the lifted precondition of
`scope`, which describe the local context. -/
def Scope.toCore (scope : Scope) : Lean.Elab.Tactic.VCGen.Scope :=
  { scope.core with eqs := scope.eqs, lastLiftedPre? := scope.lastLiftedPre? }

/-- The scope of the subgoals of a `wp` goal, for the scope `core` that core's `solve` returns. The
driver records the equations of the subgoals' local contexts in `eqs` and `symmEqs`. -/
def Scope.ofCore (scope : Scope) (core : Lean.Elab.Tactic.VCGen.Scope) : Scope :=
  { scope with core, lastLiftedPre? := core.lastLiftedPre? }

end Distillery.Tactic.Distill
