module

public import Distillery.Tactic.Distill.Shim
public import Distillery.Tactic.Distill.Holes
public import Lean.Elab.Tactic.VCGen.JoinPoint
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS
import Lean.Meta.Sym.InstantiateS

/-!
# The abstract program of a `have` and of a join point

`wpLet?` introduces the binding `x := e` at the head of the concrete program. Presume that the abstract
program is a hole. The hole becomes `have x' := ?e; ?k x'`, and the run continues at the program `?k x'`
for a variable `x'` under a hypothesis that relates `x` and `x'` (`AbstractLet.intro`):

- For a pure value, `x'` is the abstract value of `x`, and the hypothesis is the entry
  `PureRefinement x x' True R` (`wpAbstractLet?`).
- For a join point, `x'` is the abstract join point, and the hypothesis is the spec of a jump, which
  `registerJoinPoint` states. An abstract join parameter `xᵢ'` comes with the entry
  `PureRefinement xᵢ xᵢ' True Rᵢ` (`abstractJoinParams?`, `withAbstractParams`), and the value solver gives
  the abstract arguments of a jump (`abstractJump?`).
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

/-- The binding `have name : type := value; body name` for the hole `filled` of an abstract program, with
the holes `value` and `body`. -/
structure AbstractLet where
  filled : MetavarDecl × Array Expr × Expr
  name : Name
  type : Expr
  value : Expr
  body : Expr
  nondep : Bool

/-- A fresh relation between the values of the types `T` and `τ`. -/
def mkFreshRel (T τ : Expr) : VCGenM Expr := do
  shareCommon (← mkFreshExprMVar
    (← mkForallS `c .default T (← mkForallS `a .default τ (← mkSortS .zero))))

/-- The binding `have name : type := ?e; ?k name` for the hole `filled`. -/
def mkAbstractLet (filled : MetavarDecl × Array Expr × Expr) (name : Name) (type : Expr)
    (nondep : Bool) : VCGenM AbstractLet := do
  let (_, _, b) := filled
  let value ← shareCommon (← mkFreshExprMVar type)
  let body ← shareCommon (← mkFreshExprMVar (← mkForallS name .default type (← Sym.inferType b)))
  return { filled, name, type, value, body, nondep }

/-- Fill the hole of `l` with its binding `b`, and continue the goal `pre ⊑ wrp γ c b Q E ss` as the goal
`pre ⊑ wrp γ c (l.body x') Q E ss` with the locals `x' : l.type` and `h : H x'`. The proof `prf : H l.value`
instantiates `h`. -/
def AbstractLet.intro (l : AbstractLet) (goal : MVarId) (h : Name) (H prf : Expr) :
    VCGenM (Expr × Expr × MVarId) := goal.withContext do
  l.filled.2.2.mvarId!.assign
    (← mkLetS l.name l.type l.value (← mkAppS l.body (← mkBVarS 0)) l.nondep)
  restoreHoleScope l.filled
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let rhs := relArgs.back!
  let contTy ← withLocalDeclD l.name l.type fun x' => do
    let x' ← mkFVarS x'.fvarId!
    withLocalDeclD h (← betaS H #[x']) fun hx => do
      let hx ← mkFVarS hx.fvarId!
      let rhs' ← mkAppNS rhs.getAppFn
        (rhs.getAppArgs.set! (WRPApp.progIdx + 1) (← betaS l.body #[x']))
      mkForallFVarsS #[x', hx] (← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) rhs'))
  let cont ← mkFreshExprSyntheticOpaqueMVar (← shareCommon contTy) (← goal.getTag)
  goal.assign (mkApp2 cont l.value prf)
  let .goal decls g ← Sym.introN cont.mvarId! 2
    | throwError "distill: failed to introduce the abstract binding {l.name}"
  return (← mkFVarS decls[0]!, ← mkFVarS decls[1]!, g)

/-- Distill the binding `x := e` of a pure value, which `goal` has as its last local, into a binding of the
hole `filled`. The value solver closes `PureRefinement x ?e True ?R`, and the run continues with the
entry `PureRefinement x x' True R`. The guards of the solution are verification conditions. A value that no
rule abstracts is an error. A join point stays. -/
def wpAbstractLet? (scope : Scope) (goal : MVarId) (x : FVarId) (name : Name) (type : Expr)
    (nondep : Bool) (filled : Option (MetavarDecl × Array Expr × Expr)) :
    VCGenM (Option (List MVarId)) := do
  let some filled := filled | return none
  if isJoinPointName name then return none
  let .sort (.succ u) ← instantiateMVarsS (← Sym.inferType type) | return none
  let (l, v, R) ← filled.2.2.mvarId!.withContext do
    let v ← mkFreshLevelMVar
    let α' ← shareCommon (← mkFreshExprMVar (← mkSortS (.succ v)))
    return (← mkAbstractLet filled name α' nondep, v, ← mkFreshRel type α')
  goal.withContext do
    let x ← mkFVarS x
    let entry (a : Expr) : VCGenM Expr := do
      mkAppNS (← mkConstS ``Distillery.PureRefinement [u, v]) #[type, l.type, x, a, ← mkConstS ``True, R]
    let hpr ← mkFreshExprSyntheticOpaqueMVar (← shareCommon (← entry l.value))
    let H ← mkLambdaS name .default l.type (← entry (← mkBVarS 0))
    let (_, _, g) ← l.intro goal `hx H hpr
    let vcs ← solvePureRefinement scope scope.pureEnv hpr.mvarId!
    trace[Elab.Tactic.Do.vcgen] "have-abstract: {name} ↦ {← instantiateMVarsS l.value}"
    return some (g :: vcs)

/-- For each of the `n` parameters of a join point of type `jpTy`, the abstract type and the relation of
its entry, or `none` for a parameter of type `PUnit`, which the abstract join point takes as it is. The
result is `none` if the type of a parameter depends on another parameter. The second component is the type
of the abstract join point with programs of type `AProg`. -/
def abstractJoinParams? (jpTy : Expr) (n : Nat) (AProg : Expr) :
    VCGenM (Option (Array (Option (Expr × Expr)) × Expr)) := do
  let some tys ← forallBoundedTelescope jpTy n fun xs _ => do
      let tys ← xs.mapM fun x => do instantiateMVars (← Sym.inferType x)
      if tys.any (·.hasAnyFVar (xs.map (·.fvarId!)).contains) then return none
      return some (← tys.mapM (shareCommon ·))
    | return none
  let params ← tys.mapM fun T => do
    if T.isAppOf ``PUnit then return none
    let v ← mkFreshLevelMVar
    let τ ← shareCommon (← mkFreshExprMVar (← mkSortS (.succ v)))
    return some (τ, ← mkFreshRel T τ)
  let absTys := (tys.zip params).map fun (T, p) => p.map (·.1) |>.getD T
  return some (params, ← absTys.foldrM (fun τ acc => mkForallS `x .default τ acc) AProg)

/-- Run `k` with the abstract parameters `xs'` for the join parameters `xs`, and with the locals
`x₁' h₁ … xₙ' hₙ`, where `hᵢ : PureRefinement xᵢ xᵢ' True Rᵢ` for `params[i] = some (τᵢ, Rᵢ)`. -/
def withAbstractParams (params : Array (Option (Expr × Expr))) (xs : Array Expr)
    (k : Array Expr → Array Expr → VCGenM Expr) : VCGenM Expr :=
  go 0 #[] #[]
where
  go (i : Nat) (xs' bs : Array Expr) : VCGenM Expr := do
    if h : i < xs.size then
      match params[i]! with
      | none => go (i + 1) (xs'.push xs[i]) bs
      | some (τ, R) =>
        withLocalDeclD `x τ fun x' => do
        let x' ← mkFVarS x'.fvarId!
        withLocalDeclD `h (← mkEntryType (← Sym.inferType xs[i]) τ xs[i] x' R) fun hx => do
        go (i + 1) (xs'.push x') (bs.push x' |>.push (← mkFVarS hx.fvarId!))
    else k xs' bs

/-- Fill the hole of the jump `goal` with the jump `jp' v₁' … vₙ'` to the abstract join point `jp`, for
the arguments `args` of the concrete jump. The value solver abstracts each argument `vᵢ` to `vᵢ'`. Returns
the goal, the arguments `v₁' h₁ … vₙ' hₙ` of the spec of the join point, and the guards of the solutions. -/
def abstractJump? (scope : Scope) (goal : MVarId) (info : WRPApp) (jp : AbsJoinPoint)
    (args : Array Expr) : VCGenM (Option (MVarId × Array Expr × List MVarId)) := do
  let (goal, some (_, _, b)) ← fillAbstractHole goal info | return none
  let mut absArgs := #[]
  let mut entries := #[]
  let mut vcs := []
  for a in args, p in jp.params do
    let T ← Sym.inferType a
    let some (τ, R) := p |
      absArgs := absArgs.push (← mkConstS ``PUnit.unit T.getAppFn.constLevels!)
      continue
    let a' ← shareCommon (← mkFreshExprMVar τ)
    let h ← shareCommon (← mkFreshExprSyntheticOpaqueMVar (← shareCommon (← mkEntryType T τ a a' R)))
    vcs := vcs ++ (← solvePureRefinement scope scope.pureEnv h.mvarId!)
    let a' ← instantiateMVarsS a'
    absArgs := absArgs.push a'
    entries := entries.push a' |>.push h
  b.mvarId!.assign (← mkAppNS jp.abs absArgs)
  trace[Elab.Tactic.Do.vcgen] "abstract jump: {info.prog} ↦ {← instantiateMVarsS b}"
  return some (goal, entries, vcs)

end Distillery.Tactic.Distill
