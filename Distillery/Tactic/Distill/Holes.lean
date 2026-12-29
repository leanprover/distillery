module

public import Distillery.Tactic.Distill.Shim
public import Distillery.Tactic.Distill.PureRefinement
public import Distillery.Tactic.Distill.SpecDB
public import Lean.Meta.Tactic.Grind.NormSymProcs
public import Lean.Meta.Sym.Simp.Simproc
public import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS

/-!
# Holes of the abstract program

A hole is an abstract program `?F ts` whose head is an unassigned metavariable. `wpHole?` turns a
goal at `?F ts` into a goal at a hole `?G ys` with distinct variables `ys`, and `fillAbstractHole`
fills `?G ys` by the delayed assignment `?G ys := ?b`.

The arguments `ts` have the form `p[ys]` for a pattern `p` with distinct variables `ys`:

`p ::= y | _ | k | C p … p`

Here `y` is a variable, `_` is a term of a subsingleton type, `k` is a closed term, and `C` is the
constructor of a structure (`HolePattern`). The reads `r` of `p` are the projections that select `ys`
from the arguments, so `r p[ys] ≡ ys`.

If `p` has no key `k`, then `p[r xs] ≡ xs` by the η rules, so `?F := fun xs => ?G (r xs)` is the only
solution of `?F p[ys] ≡ ?G ys`. For `?F () (a, b)`, it is `fun _ x => ?G x.1 x.2`. This is nested
pattern unification (Kovács and Bocquet, WITS 2023).

If `p` has a key, the equation gives `?F` only at the arguments that pass the test
`π₁ xs = k₁ ∧ … ∧ πₙ xs = kₙ`, where `πᵢ` selects the key `kᵢ`. The hole `?F` waits, with one clause per
pattern (`WaitingHole`). Presume that the run reaches `?F 1 x` and `?F 2 y`. At `?F 2 y`, the simp set of
the run decides the test `2 = 1` of the first clause to `False`, and the goal continues at a fresh
`?G₂ y` through a proof hole `?e₂ : ?F 2 y = ?G₂ y`. After the run, `closeWaitingHoles` assigns
`?F := fun k z => if k = 1 then ?G₁ z else ?G₂ z` and proves each `?eᵢ` from the decided tests. The last
clause has no test, so a single clause for `?F 1` gives `fun _ => ?G₁`. If a goal reaches the waiting hole at
a pattern without a key, this pattern defines `?F`, and `closeWaitingHoles` proves the `?eᵢ` of the
clauses by the simp set of the run.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen.SpecAttr

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

/-! ## Projections of constructors -/

/-- The field that the projection function application `f ps (C ps as)` selects from the constructor
application `s := C ps as`, for `f` applied to the parameters. Projections of classes stay. -/
def projectCtor? (env : Environment) (f s : Expr) : Option Expr := do
  let info ← env.getProjectionFnInfo? (← f.getAppFn.constName?)
  guard <| !info.fromClass && f.getAppNumArgs == info.numParams && s.isAppOf info.ctorName
  s.getAppArgs[info.numParams + info.i]?

/-- The projection function `f`, applied to its parameters, at the structure `s`. -/
def mkProjS (f s : Expr) : SymM Expr := do
  if let some a := projectCtor? (← getEnv) f s then return a
  mkAppS f s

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

/-- The position of a leaf of a pattern: the index of its argument, and the projection functions,
applied to the structure parameters, that select it from the argument, outermost structure first. -/
structure HolePath where
  arg : Nat
  projs : Array Expr := #[]
  deriving Inhabited

/-- The leaf at the position `path` of the arguments `xs`. -/
def HolePath.read (path : HolePath) (xs : Array Expr) : SymM Expr :=
  path.projs.foldlM (fun s f => mkProjS f s) xs[path.arg]!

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

/-- Extend the pattern `p` by the term `t` at the position `path`. `none` if `t` is no pattern, such as
`v + 1`, or if it repeats a variable. `outer` is the context of the hole. -/
partial def HolePattern.add? (outer : LocalContext) (p : HolePattern) (path : HolePath) (t : Expr) :
    SymM (Option HolePattern) := do
  if t.isFVar && !p.vars.any (·.2 == t) then return some { p with vars := p.vars.push (path, t) }
  if t.hasMVar then return none
  if ← isSubsingletonType (← Sym.inferType t) then return some p
  if let .const ctor us := t.getAppFn then
    let env ← getEnv
    if let some (.ctorInfo cv) := env.find? ctor then
      if let some info := getStructureInfo? env cv.induct then
        let ps := t.getAppArgs.extract 0 cv.numParams
        let fs := t.getAppArgs.extract cv.numParams t.getAppNumArgs
        if fs.size == cv.numFields && !ps.any (·.hasAnyFVar (!outer.contains ·)) then
          let mut p := p
          for f in info.fieldNames, a in fs do
            let some proj := getProjFnForField? env cv.induct f | return none
            let proj ← mkAppNS (← mkConstS proj us) ps
            let some p' ← p.add? outer { path with projs := path.projs.push proj } a | return none
            p := p'
          return some p
  if t.hasFVar then return none
  return some { p with keys := p.keys.push (path, t) }

/-- The pattern of the arguments `xs`. -/
def holePattern? (outer : LocalContext) (xs : Array Expr) : SymM (Option HolePattern) := do
  let mut p := {}
  for h : i in [0:xs.size] do
    let some p' ← p.add? outer { arg := i } xs[i] | return none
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

/-- The binders of the hole `hole` for its arguments `xs` with the pattern `p`, the type of `hole xs`, and
`true` iff the test `π₁ xs = k₁ ∧ … ∧ πₙ xs = kₙ` of the keys is well-typed. `none` if the program
`?G (r xs)` is ill-typed: the type of `hole xs` depends on `xs`, or a key fixes the type of a variable, as in
`⟨64, y⟩ : (k : Nat) × BitVec k`. For `⟨64, 5⟩`, only the test is ill-typed. A binder takes the
`accessibleName?` of its argument. -/
def holeBinders? (hole : MVarId) (xs : Array Expr) (p : HolePattern) :
    SymM (Option (Array (Name × Expr) × Expr × Bool)) := do
  let outer := (← hole.getDecl).lctx
  let type ← instantiateMVars (← hole.getType)
  let mut ty := type
  let mut doms := #[]
  let mut dependent := false
  for x in xs do
    let .forallE nm d body _ := ty | return none
    dependent := dependent || d.hasLooseBVars
    doms := doms.push ((← accessibleName? outer x).getD nm, d)
    ty := body
  if ty.hasLooseBVars then return none
  if !dependent && (p.vars ++ p.keys).all (·.1.projs.isEmpty) then return some (doms, ty, true)
  let (varsTyped, keysTyped) ← forallBoundedTelescope type xs.size fun zs _ => do
    let read (path : HolePath) := path.projs.foldl (fun s f => .app f s) zs[path.arg]!
    let ys := p.vars.map (·.2)
    let reads := p.vars.map (read ·.1)
    let typed (leaf : HolePath × Expr) : SymM Bool := do
      let τ ← instantiateMVars (← Meta.inferType leaf.2)
      isDefEq (← Meta.inferType (read leaf.1)) (τ.replaceFVars ys reads)
    return (← p.vars.allM typed, ← p.keys.allM typed)
  unless varsTyped do return none
  return some (doms, ty, keysTyped)

/-- A fresh cell `?G` in the context of `hole` for the variables of `p`. The type of `?G ys` is `β`. -/
def mkCell (hole : MVarId) (p : HolePattern) (β : Expr) : SymM Expr := do
  let decl ← hole.getDecl
  let ty ← p.vars.foldrM (init := β) fun (_, y) acc =>
    return .forallE `y (← instantiateMVars (← Sym.inferType y)) (acc.abstract #[y]) .default
  shareCommon (← mkFreshExprMVarAt decl.lctx decl.localInstances ty)

/-- The program `?G (r xs)` for the cell `G` of the pattern `p` of the arguments `xs`, under one binder for
each argument. For a tuple `(i, o)` that `isNamedTuple` accepts, the program binds the reads by these
names: `have i := x.1; have o := x.2; ?G i o`. -/
def HolePattern.body (p : HolePattern) (outer : LocalContext) (xs : Array Expr) (G : Expr) :
    MetaM Expr := do
  let n := xs.size
  let mut haves := #[]
  -- The argument of `G` for each variable, as a term at a depth.
  let mut args : Array (Nat → Expr) := #[]
  for h : i in [0:n] do
    let paths := p.vars.filterMap fun (path, _) => if path.arg == i then some path else none
    if ← isNamedTuple outer xs[i] then
      let (haves', levels) ← tupleReads xs[i] i (n + haves.size) haves #[]
      if levels.size == paths.size then
        haves := haves'
        args := args ++ levels.map fun l depth => .bvar (depth - 1 - l)
        continue
    args := args ++ paths.map fun path depth =>
      path.projs.foldl (fun s f => .app f s) (.bvar (depth - 1 - i))
  let body := mkAppN G (args.map (· (n + haves.size)))
  return haves.foldr (fun (nm, ty, v) acc => .letE nm ty v acc true) body

/-- The function with the binders `doms` and the body `body`. -/
def mkHoleValue (doms : Array (Name × Expr)) (body : Expr) : SymM Expr :=
  shareCommon (doms.foldr (fun (nm, d) acc => .lam nm d acc .default) body)

/-- Generalize the argument `t := xs[i]` of the abstract hole of `goal` to a variable `y` with the
entry `hy : PureRefinement c y True Eq`, if the value solver recorded the solution
`PureRefinement c t True Eq` with a proof `p` in scope: the goal `G[t]` follows from the new goal
`∀ y, PureRefinement c y True Eq → G[y]` at `t` and `p`. Under `Eq`, the entry determines `y = c`,
so the new goal says no more than `G[t]`. `none` without such a solution. -/
def generalizeHoleArg? (goal : MVarId) (info : WRPApp) (xs : Array Expr) (i : Nat) :
    VCGenM (Option MVarId) := goal.withContext do
  let t := xs[i]!
  let some (ty, prf) := (← pureSolutionsExt.getState)[t]? | return none
  let ty ← instantiateMVarsS ty
  unless (ty.getArg! 5).isAppOf ``Eq do return none
  let lctx ← getLCtx
  if (← instantiateMVarsS prf).hasAnyFVar (!lctx.contains ·) || ty.hasAnyFVar (!lctx.contains ·) then
    return none
  let T ← Sym.inferType t
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let abs' ← mkAppNS abs.getAppFn (xs.set! i (← mkBVarS 1))
  let rhs ← mkAppNS (← mkAppNS info.head (info.args.set! (WRPApp.progIdx + 1) abs')) info.excessArgs
  let body ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) rhs)
  let entryTy ← mkAppNS ty.getAppFn (ty.getAppArgs.set! 3 (← mkBVarS 0))
  let newTy ← mkForallS `y .default T (← mkForallS `hy .default entryTy body)
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon newTy) (← goal.getTag)
  goal.assign (mkApp2 g t prf)
  let .goal _ g ← Sym.introN g.mvarId! 2
    | throwError "distill: failed to introduce the argument {t} of an abstract hole"
  trace[Elab.Tactic.Do.vcgen] "generalize the hole argument {t}"
  return some g

/-- Rewrite the argument `i` of the `wrp` application of `goal`, by default the concrete program,
by `hprog : info.args[i] = prog'`. -/
def rewriteProg (goal : MVarId) (info : WRPApp) (prog' hprog : Expr) (i := WRPApp.progIdx) :
    VCGenM MVarId := do
  let prog := info.args[i]!
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let wp ← mkAppNS info.head <| info.args.set! i prog'
  let target' ← mkAppNS target.getAppFn (relArgs.set! (relArgs.size - 1) (← mkAppNS wp info.excessArgs))
  let g' ← mkFreshExprSyntheticOpaqueMVar (← shareCommon target') (← goal.getTag)
  let progTy ← Sym.inferType prog
  let w ← Sym.getLevel progTy
  let motive := mkLambda `p .default progTy <|
    mkAppN target.getAppFn (relArgs.set! (relArgs.size - 1)
      (mkAppN (mkAppN info.head (info.args.set! i (mkBVar 0))) info.excessArgs))
  let hTarget := mkApp6 (mkConst ``congrArg [w, 1]) progTy (mkSort 0) prog prog' motive hprog
  goal.assign (mkApp4 (mkConst ``Eq.mpr [0]) target target' hTarget g')
  return g'.mvarId!

/-! ## Holes that wait -/

/-- The clause of a waiting hole `?F` for the pattern `p` of the arguments `args`: the goals at these
arguments continue at `cell`. The term `body` is `HolePattern.body`. `testable` iff the test of `pat` is
well-typed. -/
structure HoleClause where
  pat : HolePattern
  args : Array Expr
  cell : Expr
  body : Expr
  testable : Bool
  deriving Inhabited

/-- A goal at the arguments `args` of a waiting hole that continues at `cell`, by the clause `idx`.
The proof hole `proof` has the type `?F args = cell`. The proofs `negs` refute the tests of the earlier
clauses at `args`, and `pos` proves the test of the clause. `prog` and `specs` are the concrete program
and the specs of the goal. -/
structure HoleVisit where
  args : Array Expr
  idx : Nat
  cell : Expr
  proof : MVarId
  negs : Array Expr
  pos : Expr
  prog : Expr
  specs : SpecTheorems
  deriving Inhabited

/-- A hole that waits: its binders, the type of its applications, its clauses and its goals. -/
structure WaitingHole where
  doms : Array (Name × Expr)
  β : Expr
  clauses : Array HoleClause := #[]
  visits : Array HoleVisit := #[]
  deriving Inhabited

initialize waitingHolesExt : SymExtension (Std.HashMap MVarId WaitingHole) ←
  registerSymExtension (pure {})

/-- The waiting holes that a goal defines at a pattern without a key. -/
initialize definedHolesExt : SymExtension (Array (MVarId × WaitingHole)) ←
  registerSymExtension (pure #[])

/-- The hole `hole` is defined by a pattern without a key, and waits no longer. -/
def stopWaiting (hole : MVarId) : SymM Unit := do
  let some r := (← waitingHolesExt.getState)[hole]? | return
  waitingHolesExt.modifyState (·.erase hole)
  definedHolesExt.modifyState (·.push (hole, r))

/-- The test of the pattern `p` at the arguments `args`: the conjunction of the equations `π args = k`,
and its proof by reflexivity for arguments that have the keys of `p`. -/
def HolePattern.test (p : HolePattern) (args : Array Expr) : SymM (Expr × Expr) := do
  let mut acc : Option (Expr × Expr) := none
  for (path, k) in p.keys.reverse do
    let κ ← Sym.inferType k
    let v ← Sym.getLevel κ
    let eq ← mkAppNS (← mkConstS ``Eq [v]) #[κ, ← path.read args, k]
    let refl := mkApp2 (mkConst ``Eq.refl [v]) κ k
    acc := some <| ← match acc with
      | none => pure (eq, refl)
      | some (c, h) => do
        pure (← mkAppNS (← mkConstS ``And) #[eq, c], mkApp4 (mkConst ``And.intro) eq c refl h)
  return acc.getD (← mkConstS ``True, mkConst ``True.intro)

/-- `some (true, h : t)`, `some (false, h : ¬ t)`, or `none` if the simp set of the run leaves the
proposition `t` open. The second component is the simplified proposition. -/
def decideTest (t : Expr) : VCGenM (Option (Bool × Expr) × Expr) := do
  let some methods := (← read).simpMethods | return (none, t)
  let methods := { methods with post := methods.post >> Grind.NormSym.reduceCtorEq }
  -- The run shares the persistent simp state of `runSimp`.
  let st ← modifyGet fun s => (s.simpState, { s with simpState := {} })
  let (r, st) ← Sym.Simp.SimpM.run (Sym.Simp.simp t) methods (← read).simpConfig st
  modify fun s => { s with simpState := st }
  let .step t' h .. := r | return (none, t)
  if t'.isConstOf ``True then return (some (true, mkApp2 (mkConst ``of_eq_true) t h), t)
  if t'.isConstOf ``False then return (some (false, mkApp2 (mkConst ``of_eq_false) t h), t)
  return (none, t')

/-- `decideTest` for the test of the clause `c` at `args`. The arguments that have the keys of `c` pass
without a test, and an ill-typed test stays open. -/
def HoleClause.decide (c : HoleClause) (args : Array Expr) :
    VCGenM (Option (Bool × Expr) × Expr) := do
  let p := c.pat
  let (t, refl) ← p.test args
  if ← p.keys.allM fun (path, k) => return (← path.read args) == k then return (some (true, refl), t)
  unless c.testable do return (none, t)
  decideTest t

/-- For the abstract program `if t then a else b`, continue at `a` or `b` if the simp set of the run decides
`t`, as in `if 2 = 1 then a else b`. The step applies if no spec of the concrete program takes the `if`. A
concrete `if` with the same condition, or with a condition that the simp set decides, stays for the
split, which relates the two conditions. -/
def wpDecideAbs? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := goal.withContext do
  let abs := info.abs
  unless abs.isAppOfArity ``ite 5 do return none
  let #[β, t, inst, a, b] := abs.getAppArgs | return none
  if info.prog.isAppOf ``ite || info.prog.isAppOf ``dite then
    let c := info.prog.getArg! 1
    if (← isDefEqS c t) || (← decideTest c).1.isSome then return none
  let (some (pos, h), _) ← decideTest t | return none
  let eq := if pos then ``ite_eq_left else ``ite_eq_right
  let proof := mkAppN (mkConst eq abs.getAppFn.constLevels!) #[t, inst, h, β, a, b]
  return some (← rewriteProg goal info (if pos then a else b) proof (WRPApp.progIdx + 1))

theorem ite_eq_of_not {α : Sort u} {c : Prop} {inst : Decidable c} {a b d : α} (hc : ¬c)
    (h : b = d) : @ite α c inst a b = d := (ite_eq_right hc).trans h

/-- Assign the waiting hole `hole` with the clauses and goals `r`, and prove the equations of its goals. -/
def closeWaitingHole (hole : MVarId) (r : WaitingHole) : SymM Unit := do
  if (← hole.isAssigned) || (← hole.isDelayedAssigned) then
    let v := r.visits[0]!
    throwError "distill: a step of the run assigns the postponed hole of the program at the key \
      {v.args}:{indentExpr v.prog}"
  let n := r.clauses.size
  let m := r.doms.size
  let u ← Sym.getLevel r.β
  let bvars ← (List.range m).toArray.mapM fun i => mkBVarS (m - 1 - i)
  -- The test, its instance and the body of each clause, under the binders for `xs`.
  let parts ← r.clauses.mapM fun c => do
    let t := (← c.pat.test bvars).1
    return (t, ← mkAppNS (← mkConstS ``Classical.propDecidable) #[t], c.body)
  -- The suffixes `if testⱼ then bodyⱼ else … else bodyₙ`.
  let suffixes (parts : Array (Expr × Expr × Expr)) : SymM (Array Expr) := do
    let mut acc := parts[n - 1]!.2.2
    let mut out := #[acc]
    for j' in [0:n - 1] do
      let (t, inst, body) := parts[n - 2 - j']!
      acc ← mkAppNS (← mkConstS ``ite [u]) #[r.β, t, inst, body, acc]
      out := out.push acc
    return out.reverse
  hole.assign (← mkHoleValue r.doms (← suffixes parts)[0]!)
  for v in r.visits do
    let parts ← parts.mapM fun (t, inst, body) =>
      return (← instantiateRevS t v.args, ← instantiateRevS inst v.args, ← instantiateRevS body v.args)
    let S ← suffixes parts
    let i := v.idx
    let (t, inst, body) := parts[i]!
    let mut p := if i + 1 == n then mkApp2 (mkConst ``Eq.refl [u]) r.β v.cell
      else mkAppN (mkConst ``ite_eq_left [u]) #[t, inst, v.pos, r.β, body, S[i + 1]!]
    for j' in [0:i] do
      let j := i - 1 - j'
      let (t, inst, body) := parts[j]!
      p := mkAppN (mkConst ``ite_eq_of_not [u]) #[r.β, t, inst, body, S[j + 1]!, v.cell, v.negs[j]!, p]
    v.proof.assign p
  waitingHolesExt.modifyState (·.erase hole)

/-- Replace the delayed assignment `?h xs := ?b` of `d` by `?h := fun xs => b`, where `b` is the value of
`?b`. An unapplied occurrence of `?h`, such as the continuation of a bind, needs the ordinary
assignment. -/
def resolveDelayedHole (h : MVarId) (d : DelayedMetavarAssignment) : MetaM Unit := do
  let b ← instantiateMVars (mkMVar d.mvarIdPending)
  let val ← withLCtx' (← d.mvarIdPending.getDecl).lctx (mkLambdaFVars d.fvars b)
  modifyMCtx fun mctx => { mctx with dAssignment := mctx.dAssignment.erase h }
  h.assign val

/-- Give each finished hole of the program `e` an ordinary assignment, so that `instantiateMVarsS` reads its
program. A hole is finished if its program has no open metavariable. The worklist of the run is
depth-first, so the goals of the waiting holes in a finished program are done, and these holes close. -/
partial def finishHoles (e : Expr) : SymM Unit := do
  let _ ← go e |>.run {}
where
  go (e : Expr) : StateRefT (Std.HashSet MVarId) SymM Unit := do
    for h in (e.collectMVars {}).result do
      if (← get).contains h then continue
      modify (·.insert h)
      if let some v ← getExprMVarAssignment? h then
        go v
      else if let some d ← getDelayedMVarAssignment? h then
        go (mkMVar d.mvarIdPending)
        unless (← instantiateMVars (mkMVar d.mvarIdPending)).hasExprMVar do resolveDelayedHole h d
      else if let some r := (← waitingHolesExt.getState)[h]? then
        for c in r.clauses do go c.cell
        if ← r.clauses.allM fun c => return !(← instantiateMVars c.cell).hasExprMVar then
          closeWaitingHole h r

/-- Turn the goal at a hole `?F xs` into a goal at a hole `?G ys` with distinct variables `ys`, or into a
goal at an earlier cell of `?F`. If `?F` is finished, the goal continues at its program. An argument that has a free variable, and that has a key or is no pattern,
first becomes a variable if the value solver recorded its solution (`generalizeHoleArg?`): for
`pure (x + 1) >>= k`, the hole `?k (x + 1)` becomes `?k y`. The step also reduces the projections of
constructors in the abstract program, so a given program `set (x, y).1` matches `set x`. -/
def wpHole? (specs : SpecTheorems) (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) :=
    goal.withContext do
  let mut abs := info.abs
  if let .mvar hole := abs.getAppFn then
    if (← hole.isAssigned) || (← hole.isDelayedAssigned) then
      finishHoles abs
    abs ← instantiateMVarsS abs
  abs ← reduceCtorProjs abs
  unless isSameExpr info.abs abs do return some (← setAbs goal info abs)
  let .mvar hole := abs.getAppFn | return none
  unless (← hole.getKind) matches .natural && !(← hole.isDelayedAssigned) do return none
  let xs := abs.getAppArgs
  if isDistinctFVars xs then
    unless xs.isEmpty do stopWaiting hole
    return none
  let decl ← hole.getDecl
  for h : i in [0:xs.size] do
    if xs[i].isFVar || !xs[i].hasFVar then continue
    if let some p ← HolePattern.add? decl.lctx {} { arg := i } xs[i] then
      if p.keys.isEmpty then continue
    if let some g ← generalizeHoleArg? goal info xs i then return some g
  let r? := (← waitingHolesExt.getState)[hole]?
  let some p ← holePattern? decl.lctx xs
    | if r?.isSome then
        throwError "distill: the run postpones a hole at closed keys, and a goal reaches the hole at \
          the open arguments {xs}"
      return none
  let some (doms, β, testable) ← holeBinders? hole xs p | return none
  if p.keys.isEmpty then
    let G ← mkCell hole p β
    stopWaiting hole
    hole.assign (← mkHoleValue doms (← p.body decl.lctx xs G))
    return some (← setAbs goal info (← mkAppNS G (p.vars.map (·.2))))
  let β ← shareCommon β
  let mut r := r?.getD { doms, β }
  let mut negs := #[]
  let mut found := none
  for h : j in [0:r.clauses.size] do
    let c := r.clauses[j]
    match ← c.decide xs with
    | (some (true, pos), _) => found := some (j, pos); break
    | (some (false, neg), _) => negs := negs.push neg
    | (none, t) =>
      let some v := r.visits.find? (·.idx == j) | unreachable!
      let key ← v.proof.withContext <| addMessageContext m!"{c.args}"
      throwError "distill: the simp set of the run does not decide whether the key {xs} of a \
        postponed hole is the key {key}:{indentExpr t}"
  let (idx, pos) ← match found with
    | some res => pure res
    | none => do
      let cell ← mkCell hole p β
      let body ← shareCommon (← p.body decl.lctx xs cell)
      r := { r with clauses := r.clauses.push { pat := p, args := xs, cell, body, testable } }
      pure (r.clauses.size - 1, (← p.test xs).2)
  let c := r.clauses[idx]!
  let cell ← mkAppNS c.cell (← c.pat.vars.mapM (·.1.read xs))
  let e ← mkFreshExprSyntheticOpaqueMVar
    (← shareCommon (← mkAppNS (← mkConstS ``Eq [← Sym.getLevel r.β]) #[r.β, abs, cell]))
  let visit : HoleVisit :=
    { args := xs, idx, cell, proof := e.mvarId!, negs, pos, prog := info.prog, specs }
  waitingHolesExt.modifyState (·.insert hole { r with visits := r.visits.push visit })
  trace[Elab.Tactic.Do.vcgen] "waiting hole {mkMVar hole} at {xs}: clause {idx}"
  let info := { info with args := info.args.set! (WRPApp.progIdx + 1) abs }
  return some (← rewriteProg goal info cell e (WRPApp.progIdx + 1))

/-- A proof of `a = b` for programs of type `β`, by reflexivity after the simp set of the run. -/
def proveProgEq? (specs : SpecTheorems) (β a b : Expr) : VCGenM (Option Expr) := do
  let u ← Sym.getLevel β
  if ← isDefEqS a b then return some (mkApp2 (mkConst ``Eq.refl [u]) β b)
  let simp (e : Expr) : VCGenM (Expr × Expr) := do
    match ← runSimp { specs } Sym.Simp.simp e with
    | .rfl .. => return (e, mkApp2 (mkConst ``Eq.refl [u]) β e)
    | .step e' h .. => return (← shareCommon e', h)
  let (a', ha) ← simp a
  let (b', hb) ← simp b
  unless ← isDefEqS a' b' do return none
  return some (mkApp6 (mkConst ``Eq.trans [u]) β a b' b ha (mkApp4 (mkConst ``Eq.symm [u]) β b b' hb))

/-- Prove the equations of the goals of the holes that a pattern without a key defined, and close the
holes that still wait. -/
def closeWaitingHoles : VCGenM Unit := do
  for (hole, r) in (← definedHolesExt.getState) do
    for v in r.visits do
      v.proof.withContext do
      finishHoles (mkMVar hole)
      finishHoles v.cell
      let cell ← instantiateMVarsS v.cell
      let inst ← reduceCtorProjs (← instantiateMVarsS (← mkAppNS (← shareCommon (mkMVar hole)) v.args))
      if inst.hasExprMVar || cell.hasExprMVar then
        throwError "distill: the run leaves the program of a postponed hole open, so it cannot compare it with \
          the program at the key {v.args}:{indentExpr v.prog}"
      let some h ← proveProgEq? v.specs r.β inst cell
        | let thms ← SpecTheorems.findSpecs v.specs v.prog
          let cands := if thms.isEmpty then m!"" else m!" Candidates were {thms.map (·.proof)}."
          throwError "No spec applicable to the program at the key {v.args} of a postponed hole: the \
            abstract program does not match.{cands}\n\
            The program:{indentExpr v.prog}\n\
            The abstract program of the hole at the key:{indentExpr inst}\n\
            The abstract program that the goal at the key synthesizes:{indentExpr cell}"
      v.proof.assign h
  definedHolesExt.modifyState fun _ => #[]
  for (hole, _) in (← waitingHolesExt.getState) do
    if let some r := (← waitingHolesExt.getState)[hole]? then closeWaitingHole hole r

/-! ## The assignment -/

/-- Fill the hole of the abstract program of `goal` with a fresh metavariable `?b` of the goal's
context, which a rule then assigns: a bare hole `?G` by `?G := ?b`, and a hole `?G ys` at distinct
variables by the delayed assignment `?G ys := ?b`, which the frontend resolves after the run. Returns
the goal at `?b`, and the declaration of the hole, `ys` and `?b`. Another abstract program stays. -/
def fillAbstractHole (goal : MVarId) (info : WRPApp) :
    VCGenM (MVarId × Option (MetavarDecl × Array Expr × Expr)) := do
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let .mvar hole := abs.getAppFn | return (goal, none)
  let ys := abs.getAppArgs
  unless (← hole.getKind) matches .natural && !(← hole.isDelayedAssigned) && isDistinctFVars ys do
    return (goal, none)
  let b ← shareCommon (← mkFreshExprMVar (← Sym.inferType abs))
  let filled := some (← hole.getDecl, ys, b)
  if ys.isEmpty then
    hole.assign b
    return (goal, filled)
  assignDelayedMVar hole ys b.mvarId!
  return (← setAbs goal info b, filled)

/-- Give the holes that a rule left in the abstract program of the filled hole `filled` the hole's
context. A rule creates its holes in the goal's context, which also holds the variables that the run
introduced, such as the concrete state or a concrete loop value. The holes of a delayed assignment
`?h xs := ?b` take the context of `?h` extended by `xs`, the scope of a solution of the pattern
`?h xs`. The variables `xs` keep the order of the goal's context, by which `Sym` decides the scope of a
metavariable. So a later step recognizes a variable of the run as outside of the hole (`outsideHole?`),
and abstracts it through its entry. The maximal free variable of a term with a hole depends on the
hole's context, so the cache of `Sym.getMaxFVar?` starts afresh after a change. -/
def restoreHoleScope (filled : Option (MetavarDecl × Array Expr × Expr)) : VCGenM Unit := do
  let some (decl, xs, b) := filled | return
  -- `?b` has the context of the goal that `fillAbstractHole` filled, which holds `xs`.
  let bLCtx := (← b.mvarId!.getDecl).lctx
  let mut lctx := decl.lctx
  let decls := (xs.filterMap (bLCtx.find? ·.fvarId!)).qsort (·.index < ·.index)
  unless decls.size == xs.size do return
  for xd in decls do
    let out (e : Expr) := e.hasAnyFVar (!lctx.contains ·)
    if out (← instantiateMVars xd.type) || xd.value?.any out then return
    lctx := lctx.addDecl xd
  let outOfScope (e : Expr) := e.hasAnyFVar fun fv => !lctx.contains fv
  let mut changed := false
  for mv in ← getMVars (← instantiateMVarsS b) do
    let d ← mv.getDecl
    unless d.kind matches .natural do continue
    unless d.lctx.numIndices > decl.lctx.numIndices do continue
    if outOfScope (← instantiateMVars d.type) then continue
    modifyMCtx (·.modifyExprMVarDecl mv fun d =>
      { d with lctx, localInstances := decl.localInstances })
    changed := true
  if changed then
    (modify fun s => { s with maxFVar := {} } : Sym.SymM Unit)

/-- The test whether a term mentions a free variable outside the context of the abstract hole of
`info`, or `none` if the abstract program is not a hole. The context of the hole `?G ys` holds `ys`. -/
def outsideHole? (info : WRPApp) : VCGenM (Option (Expr → Bool)) := do
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let .mvar hole := abs.getAppFn | return none
  let decl ← hole.getDecl
  let ys := abs.getAppArgs
  return some fun e => e.hasAnyFVar fun fv => !decl.lctx.contains fv && !ys.contains (.fvar fv)

end Distillery.Tactic.Distill
