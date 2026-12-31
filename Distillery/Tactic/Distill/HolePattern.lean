module

public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Util
public import Lean.Meta.Sym.Grind
public import Lean.Meta.Sym.InferType
public import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InstantiateMVarsS

/-!
# Patterns of holes

A hole `?F` of the abstract program occurs applied to terms `ts`, as an abstract program `?F ts` or as an
abstract value such as `?g (a, b)`. The solvable arguments `ts` have the form `p[ys]` for a pattern `p` with distinct variables `ys`:

`p ::= y | _ | k | C p … p`

Here `y` is a variable, `_` is a term of a subsingleton type, `k` is a closed term, and `C` is the
constructor of a structure (`HolePattern`). The reads `r` of `p` are the projections that select `ys`
from the arguments, so `r p[ys] ≡ ys`.

If `p` has no key `k`, then `p[r xs] ≡ xs` by the η rules, so `?F := fun xs => ?G (r xs)` is the only
solution of `?F p[ys] ≡ ?G ys`. For `?F () (a, b)`, it is `fun _ x => ?G x.1 x.2`. This is nested
pattern unification (Kovács and Bocquet, WITS 2023).

If `p` has a key, the equation gives `?F` only at the arguments that pass the test
`π₁ xs = k₁ ∧ … ∧ πₙ xs = kₙ`, where `πᵢ` selects the key `kᵢ` (`HolePattern.test`).

`wpHole?` solves programs with these patterns, and `assignValue` solves values: for
`?g (a, b) = b + a`, the solution is `?g := fun x => x.2 + x.1`.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen

namespace Distillery.Tactic.Distill

/-! ## Projections of constructors -/

/-- The field that the projection function application `f ps (C ps as)` selects from the constructor
application `s := C ps as`, for `f` applied to the parameters. Projections of classes stay. -/
def projectCtor? (env : Environment) (f s : Expr) : Option Expr := do
  let info ← env.getProjectionFnInfo? (← f.getAppFn.constName?)
  guard <| !info.fromClass && f.getAppNumArgs == info.numParams && s.isAppOf info.ctorName
  s.getAppArgs[info.numParams + info.i]?

/-- The field of the structure `s` that the projection function `proj` selects. The type of `s` gives the
parameters of `proj`. -/
def readField (s : Expr) (proj : Name) : MetaM Expr := do
  let some info ← getProjectionFnInfo? proj | throwError "distill: {proj} is no projection function"
  if s.isAppOf info.ctorName then
    if let some a := s.getAppArgs[info.numParams + info.i]? then return a
  let ty ← whnf (← Meta.inferType s)
  return .app (mkAppN (.const proj ty.getAppFn.constLevels!) (ty.getAppArgs.extract 0 info.numParams)) s

/-- The results of `reduceCtorProjs`. The goals of a run share their abstract programs, so each step
visits only the new terms. -/
initialize ctorProjsExt : SymExtension (Std.HashMap ExprPtr Expr) ← registerSymExtension (pure {})

/-- Reduce every projection of a constructor in `e`: `set (x, y).1` becomes `set x`. -/
partial def reduceCtorProjs (e : Expr) : SymM Expr := do
  match e with
  | .lit _ | .mvar _ | .bvar _ | .fvar _ | .const .. | .sort _ => return e
  | _ =>
  if let some r := (← ctorProjsExt.getState)[ExprPtr.mk e]? then return r
  let r ← match e with
    | .app f a =>
      let f' ← reduceCtorProjs f
      let a' ← reduceCtorProjs a
      if let some r := projectCtor? (← getEnv) f' a' then pure r
      else if f'.isLambda && !f.isLambda then reduceCtorProjs (← betaS f' #[a'])
      else e.updateAppS! f' a'
    | .proj _ i s =>
      let s' ← reduceCtorProjs s
      match (← getEnv).find? (s'.getAppFn.constName?.getD .anonymous) with
      | some (.ctorInfo c) =>
        match s'.getAppArgs[c.numParams + i]? with
        | some r => pure r
        | none => e.updateProjS! s'
      | _ => e.updateProjS! s'
    | .mdata _ a => e.updateMDataS! (← reduceCtorProjs a)
    | .lam _ d b _ => e.updateLambdaS! (← reduceCtorProjs d) (← reduceCtorProjs b)
    | .forallE _ d b _ => e.updateForallS! (← reduceCtorProjs d) (← reduceCtorProjs b)
    | .letE _ t v b _ =>
      e.updateLetS! (← reduceCtorProjs t) (← reduceCtorProjs v) (← reduceCtorProjs b)
    | _ => pure e
  ctorProjsExt.modifyState (·.insert (ExprPtr.mk e) r)
  return r

/-! ## Patterns -/

/-- `true` iff `xs` are distinct variables. -/
def isDistinctFVars (xs : Array Expr) : Bool :=
  xs.all (·.isFVar) && (xs.toList.map (·.fvarId!)).eraseDups.length == xs.size

/-- The position of a leaf of a pattern: the index of its argument, and the projection functions that
select it from the argument, outermost structure first. -/
structure HolePath where
  arg : Nat
  projs : Array Name := #[]
  deriving Inhabited

/-- The leaf at the position `path` of the arguments `xs`. -/
def HolePath.read (path : HolePath) (xs : Array Expr) : MetaM Expr :=
  path.projs.foldlM readField xs[path.arg]!

/-- The pattern of the arguments of a hole: its variables with their positions, and its keys with
their positions. -/
structure HolePattern where
  vars : Array (HolePath × Expr) := #[]
  keys : Array (HolePath × Expr) := #[]
  deriving Inhabited

/-- `true` iff any two terms of type `type` are definitionally equal: `type` is a proposition, `Unit`
or `PUnit`. -/
def isSubsingletonType (type : Expr) : SymM Bool := do
  if type.isConstOf ``Unit || type.isConstOf ``PUnit then return true
  return (← Sym.getLevel type).isZero

/-- `true` iff `t` is a variable that is a constant for the hole `hole`: a local definition in the context of
the hole, or a variable that the type of the hole mentions. For `?F : Nat × Nat → StateM (BitVec n) Unit`, a program of `?F` that abstracts `n` is
ill-typed. -/
def isRigidFVar (hole : MVarId) (t : Expr) : SymM Bool := do
  let .fvar x := t | return false
  let decl ← hole.getDecl
  unless decl.lctx.contains x do return false
  return (← x.isLetVar) || (← instantiateMVars decl.type).hasAnyFVar (· == x)

/-- Extend the pattern `p` by the term `t` at the position `path`. `none` if `t` is no pattern, such as
`v + 1` or a local definition outside the context of `hole`, or if it repeats a variable. A variable with `isRigidFVar` is a key. -/
partial def HolePattern.add? (hole : MVarId) (p : HolePattern) (path : HolePath) (t : Expr) :
    SymM (Option HolePattern) := do
  if t.isFVar then
    if ← isRigidFVar hole t then return some { p with keys := p.keys.push (path, t) }
    if !(← t.fvarId!.isLetVar) && !p.vars.any (·.2 == t) then return some { p with vars := p.vars.push (path, t) }
  if ← isSubsingletonType (← Sym.inferType t) then return some p
  if t.hasMVar then return none
  if let .const ctor _ := t.getAppFn then
    let env ← getEnv
    if let some (.ctorInfo cv) := env.find? ctor then
      if let some info := getStructureInfo? env cv.induct then
        let fs := t.getAppArgs.extract cv.numParams t.getAppNumArgs
        if fs.size == cv.numFields then
          let mut p := p
          for f in info.fieldNames, a in fs do
            let some proj := getProjFnForField? env cv.induct f | return none
            let some p' ← p.add? hole { path with projs := path.projs.push proj } a | return none
            p := p'
          return some p
  if t.hasFVar then return none
  return some { p with keys := p.keys.push (path, t) }

/-- The pattern of the arguments `xs` of `hole`. -/
def holePattern? (hole : MVarId) (xs : Array Expr) : SymM (Option HolePattern) := do
  let mut p := {}
  for h : i in [0:xs.size] do
    let some p' ← p.add? hole { arg := i } xs[i] | return none
    p := p'
  return some p

/-- The name of `e` if `e` is a variable with an accessible name that `lctx` does not contain. The
`binderNameHint` of a spec gives such names to the variables that the run introduces. -/
def accessibleName? (lctx : LocalContext) (e : Expr) : MetaM (Option Name) := do
  let .fvar x := e | return none
  let name ← x.getUserName
  return if lctx.contains x || name.hasMacroScopes then none else some name

/-- `true` iff `t` is a right-nested tuple of variables with an `accessibleName?`, such as
`(i, s, o)`. -/
partial def isNamedTuple (lctx : LocalContext) (t : Expr) : MetaM Bool := do
  let_expr Prod.mk _ _ a b := t | return false
  return (← accessibleName? lctx a).isSome &&
    ((← accessibleName? lctx b).isSome || (← isNamedTuple lctx b))

/-- The reads of the variables of the tuple `t` off the variable `x`, in the encoding of the `do`
elaborator: `have i := x.1; have __s := x.2; have s := __s.1; have o := __s.2` for `(i, s, o)`. A
variable is given by its level, the number of binders outside of it. Returns the binders, extended by
the reads, and the levels of the components. -/
partial def tupleReads (t : Expr) (x : Nat) (depth : Nat) (reads : Array (Name × Expr × Expr))
    (levels : Array Nat) : MetaM (Array (Name × Expr × Expr) × Array Nat) := do
  let_expr f@Prod.mk α β a b := t | return (reads, levels)
  let proj (n : Name) (depth : Nat) := mkApp3 (.const n f.constLevels!) α β (.bvar (depth - 1 - x))
  let reads := reads.push (← a.fvarId!.getUserName, α, proj ``Prod.fst depth)
  let levels := levels.push depth
  let depth := depth + 1
  if let .fvar y := b then
    return (reads.push (← y.getUserName, β, proj ``Prod.snd depth), levels.push depth)
  tupleReads b depth (depth + 1) (reads.push (`__s, β, proj ``Prod.snd depth)) levels

/-- A fresh cell `?G` in the context of `hole` for the variables of `p`. The type of `?G ys` is `β`. -/
def mkCell (hole : MVarId) (p : HolePattern) (β : Expr) : SymM Expr := do
  let decl ← hole.getDecl
  let ty ← p.vars.foldrM (init := β) fun (_, y) acc =>
    return .forallE `y (← instantiateMVars (← Sym.inferType y)) (acc.abstract #[y]) .default
  shareCommon (← mkFreshExprMVarAt decl.lctx decl.localInstances ty)

/-- The program `?G (r xs)` for the cell `G` of the pattern `p` of the arguments `xs`, under one binder for
each argument. The term `reads[i]` is the read `r xs` of the variable `p.vars[i]`. For a tuple `(i, o)`
that `isNamedTuple` accepts, the program binds the reads by these names:
`have i := x.1; have o := x.2; ?G i o`. The types of these bindings come from the tuple, so an
argument whose binder type in `doms` depends on the other arguments has none. -/
def HolePattern.body (p : HolePattern) (outer : LocalContext) (xs : Array Expr)
    (doms : Array (Name × Expr)) (reads : Array Expr) (G : Expr) : MetaM Expr := do
  let n := xs.size
  let mut haves := #[]
  -- The argument of `G` for each variable, as a term at a depth.
  let mut args : Array (Nat → Expr) := #[]
  for h : i in [0:n] do
    let reads := (p.vars.zip reads).filterMap fun ((path, _), r) => if path.arg == i then some r else none
    if ← pure !doms[i]!.2.hasLooseBVars <&&> isNamedTuple outer xs[i] then
      let (haves', levels) ← tupleReads xs[i] i (n + haves.size) haves #[]
      if levels.size == reads.size then
        haves := haves'
        args := args ++ levels.map fun l depth => .bvar (depth - 1 - l)
        continue
    args := args ++ reads.map fun r depth => r.liftLooseBVars 0 (depth - n)
  let body := mkAppN G (args.map (· (n + haves.size)))
  return haves.foldr (fun (nm, ty, v) acc => .letE nm ty v acc true) body

/-- The test of the pattern `p` at the arguments `args`: the conjunction of the equations `π args = k`,
and its proof by reflexivity for arguments that have the keys of `p`. The equation is `HEq (π args) k` if
`hetero` holds for the key: for `?F : (k : Nat) → BitVec k → _` at `?F 64 5`, the test is
`k = 64 ∧ HEq b 5`. -/
def HolePattern.test (p : HolePattern) (hetero : Array Bool) (args : Array Expr) :
    SymM (Expr × Expr) := do
  let mut acc : Option (Expr × Expr) := none
  for ((path, k), het) in (p.keys.zip hetero).reverse do
    let κ ← Meta.inferType k
    let v ← Meta.getLevel κ
    let a ← path.read args
    let eq ← if het then pure (mkApp4 (mkConst ``HEq [v]) (← Meta.inferType a) a κ k)
      else pure (mkApp3 (mkConst ``Eq [v]) κ a k)
    let refl := mkApp2 (mkConst (if het then ``HEq.refl else ``Eq.refl) [v]) κ k
    acc := some <| match acc with
      | none => (eq, refl)
      | some (c, h) => (mkAnd eq c, mkApp4 (mkConst ``And.intro) eq c refl h)
  let some (t, h) := acc | return (← mkConstS ``True, mkConst ``True.intro)
  return (← shareCommon t, h)

/-- The function with the binders `doms` and the body `body`. -/
def mkHoleValue (doms : Array (Name × Expr)) (body : Expr) : SymM Expr :=
  shareCommon (doms.foldr (fun (nm, d) acc => .lam nm d acc .default) body)

/-- The clause of a hole `?F` for the pattern `pat` of the arguments `args`: the goals at these arguments
continue at `cell`. The terms `body` (`HolePattern.body`) and `test` (`HolePattern.test`) are under one
binder for each argument. -/
structure HoleClause where
  pat : HolePattern
  hetero : Array Bool
  args : Array Expr
  cell : Expr
  body : Expr
  test : Expr
  deriving Inhabited

/-- The binders of the hole `hole` for its arguments `xs`, the type of `hole xs`, and the clause of the
pattern `p` of `xs`. `none` if the program `?G (r xs)` is ill-typed: the type of `hole xs` depends on `xs`,
or a key fixes the type of a variable, as in `⟨64, y⟩ : (k : Nat) × BitVec k`. Also `none` if the type of a
variable mentions a variable that `p` leaves out, as in `⟨x, h.1, y⟩` for a type of `y` that mentions
`h.1`. A binder takes the `accessibleName?` of its argument. -/
def mkClause? (hole : MVarId) (xs : Array Expr) (p : HolePattern) :
    SymM (Option (Array (Name × Expr) × Expr × HoleClause)) := do
  let outer := (← hole.getDecl).lctx
  let type ← instantiateMVars (← hole.getType)
  let mut ty := type
  let mut doms := #[]
  for x in xs do
    let .forallE nm d body _ := ty | return none
    doms := doms.push ((← accessibleName? outer x).getD nm, d)
    ty := body
  let β := ty
  if β.hasLooseBVars then return none
  let simple := !doms.any (·.2.hasLooseBVars) && (p.vars ++ p.keys).all (·.1.projs.isEmpty)
  let cell ← mkCell hole p β
  if (← cell.mvarId!.getType).hasAnyFVar (!outer.contains ·) then return none
  let β ← shareCommon β
  forallBoundedTelescope type xs.size fun zs _ => do
    let reads ← p.vars.mapM fun (path, _) => do shareCommon (← path.read zs)
    unless simple || (← isTypeCorrect (mkAppN cell reads)) do return none
    let hetero ← p.keys.mapM fun (path, k) => do
      if simple then return false
      return !(← isDefEq (← Meta.inferType (← path.read zs)) (← Meta.inferType k))
    let test ← shareCommon ((← p.test hetero zs).1.abstract zs)
    let body ← shareCommon (← p.body outer xs doms (reads.map (·.abstract zs)) cell)
    return some (doms, β, { pat := p, hetero, args := xs, cell, body, test })

/-- Raise the error for the abstract program `prog` with a variable of the run. -/
def throwRunVariable {α : Type} (prog : Expr) : MetaM α :=
  throwError "distill: the synthesized abstract program mentions a variable that the run \
    introduced, such as the concrete state:{indentExpr prog}"

end Distillery.Tactic.Distill
