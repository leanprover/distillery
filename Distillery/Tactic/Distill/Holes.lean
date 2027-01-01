module

public import Distillery.Tactic.Distill.Shim
public import Distillery.Tactic.Distill.Vendor.Util
public import Distillery.Tactic.Distill.PureRefinement
public import Distillery.Tactic.Distill.HolePattern
public import Distillery.Tactic.Distill.SpecDB
public import Lean.Meta.Tactic.Grind.NormSymProcs
public import Lean.Meta.Sym.Simp.Simproc
public import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS

/-!
# Holes of the abstract program

A hole is an abstract program `?F ts` whose head is an unassigned metavariable. `wpHole?` turns a
goal at `?F ts` into a goal at a hole `?G ys` with distinct variables `ys`, and `fillAbstractHole`
fills `?G ys` by the delayed assignment `?G ys := ?b`.

The arguments `ts` are a pattern `p[ys]` (`HolePattern.lean`). Without a key in `p`, the assignment
`?F := fun xs => ?G (r xs)` for the reads `r` of `p` is the only solution of `?F p[ys] ≡ ?G ys`.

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

/-- Simplify `HEq a b` to `a = b` for terms `a` and `b` of one type. -/
def reduceHEq : Sym.Simp.Simproc := fun e => do
  let_expr f@HEq α a β b := e | return .rfl
  unless α == β do return .rfl
  let us := f.constLevels!
  return .step (← mkAppNS (← mkConstS ``Eq us) #[α, a, b]) (mkApp3 (mkConst ``heq_eq_eq us) α a b)

/-- `some (true, h : t)`, `some (false, h : ¬ t)`, or `none` if the simp set of the run leaves the
proposition `t` open. The second component is the simplified proposition. -/
def decideTest (t : Expr) : VCGenM (Option (Bool × Expr) × Expr) := do
  let some methods := (← read).simpMethods | return (none, t)
  let methods := { methods with post := methods.post >> reduceHEq >> Grind.NormSym.reduceCtorEq }
  -- The persistent simp state of the run holds results for the methods of the run only.
  let .step t' h .. ← Sym.Simp.SimpM.run' (Sym.Simp.simp t) methods (← read).simpConfig
    | return (none, t)
  if t'.isConstOf ``True then return (some (true, mkApp2 (mkConst ``of_eq_true) t h), t)
  if t'.isConstOf ``False then return (some (false, mkApp2 (mkConst ``of_eq_false) t h), t)
  return (none, t')

/-- `decideTest` for the test of the clause `c` at `args`. The arguments that have the keys of `c` pass
without a test. -/
def HoleClause.decide (c : HoleClause) (args : Array Expr) :
    VCGenM (Option (Bool × Expr) × Expr) := do
  let (t, refl) ← c.pat.test c.hetero args
  if ← c.pat.keys.allM fun (path, k) => return (← path.read args) == k then return (some (true, refl), t)
  decideTest t

/-- Simplify the abstract program of a goal that no spec takes in its present form. The step reduces the
projections of constructors, so a given program `set (x, y).1` matches `set x`. For the program
`if t then a else b`, it continues at `a` or `b` if the simp set of the run decides `t`, as in
`if 2 = 1 then a else b`. A concrete `if` with the same condition, or with a condition that the simp set
decides, stays for the split, which relates the two conditions. -/
def wpSimpAbs? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := goal.withContext do
  let abs := info.abs
  let abs' ← reduceCtorProjs abs
  unless isSameExpr abs abs' do return some (← setAbs goal info abs')
  let isDite := abs.isAppOfArity ``dite 5
  unless isDite || abs.isAppOfArity ``ite 5 do return none
  let #[β, t, inst, a, b] := abs.getAppArgs | return none
  if info.prog.isAppOf ``ite || info.prog.isAppOf ``dite then
    let c := info.prog.getArg! 1
    if (← isDefEqS c t) || (← decideTest c).1.isSome then return none
  let (some (pos, h), _) ← decideTest t | return none
  let us := abs.getAppFn.constLevels!
  let branch := if pos then a else b
  if isDite then
    let eq := if pos then ``dite_eq_left else ``dite_eq_right
    let proof := mkAppN (mkConst eq us) #[t, inst, h, β, a, b]
    return some (← rewriteProg goal info (← betaS branch #[← shareCommon h]) proof (WRPApp.progIdx + 1))
  let eq := if pos then ``ite_eq_left else ``ite_eq_right
  let proof := mkAppN (mkConst eq us) #[t, inst, h, β, a, b]
  return some (← rewriteProg goal info branch proof (WRPApp.progIdx + 1))

theorem ite_eq_of_not {α : Sort u} {c : Prop} {inst : Decidable c} {a b d : α} (hc : ¬c)
    (h : b = d) : @ite α c inst a b = d := (ite_eq_right hc).trans h

/-- Assign the waiting hole `hole` with the clauses and goals `r`, and prove the equations of its goals. -/
def closeWaitingHole (hole : MVarId) (r : WaitingHole) : SymM Unit := do
  if (← hole.isAssigned) || (← hole.isDelayedAssigned) then
    let v := r.visits[0]!
    throwError "distill: a step of the run assigns the postponed hole of the program at the key \
      {v.args}:{indentExpr v.prog}"
  let n := r.clauses.size
  let u ← Sym.getLevel r.β
  -- The test, its instance and the body of each clause, under the binders for `xs`.
  let parts ← r.clauses.mapM fun c => do
    return (c.test, ← mkAppNS (← mkConstS ``Classical.propDecidable) #[c.test], c.body)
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

/-- Replace the delayed assignment of each hole in `e` by an ordinary one: `?h xs := ?b` becomes
`?h := fun xs => b`, where `b` is the value of `?b`. An unapplied occurrence of `?h`, such as the
continuation of a bind, needs the ordinary assignment. The walk follows the raw assignment of each
metavariable and resolves the innermost hole first, so that each pending value is instantiated once
and every outer abstraction skips the closed lambdas below it. -/
partial def resolveDelayedHoles (e : Expr) : MetaM Unit := do
  let _ ← go e |>.run {}
where
  go (e : Expr) : StateRefT (Std.HashSet MVarId) MetaM Unit := do
    for mv in (e.collectMVars {}).result do
      if (← get).contains mv then continue
      modify (·.insert mv)
      if let some v ← getExprMVarAssignment? mv then
        go v
      else if let some d ← getDelayedMVarAssignment? mv then
        go (mkMVar d.mvarIdPending)
        resolveDelayedHole mv d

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
goal at an earlier cell of `?F`. If `?F` is finished, the goal continues at its program. An argument that
has a free variable, and that has a key or is no pattern, first becomes a variable if the value solver
recorded its solution (`generalizeHoleArg?`): for `pure (x + 1) >>= k`, the hole `?k (x + 1)` becomes
`?k y`. The step also reduces the projections of constructors in `xs` and in a finished program. -/
def wpHole? (specs : SpecTheorems) (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) :=
    goal.withContext do
  let .mvar hole := info.abs.getAppFn | return none
  let mut abs := info.abs
  if (← hole.isAssigned) || (← hole.isDelayedAssigned) then finishHoles abs
  abs ← reduceCtorProjs (← instantiateMVarsS abs)
  unless isSameExpr info.abs abs do
    let lctx ← getLCtx
    if abs.hasAnyFVar (!lctx.contains ·) then throwRunVariable abs
    return some (← setAbs goal info abs)
  unless (← hole.getKind) matches .natural && !(← hole.isDelayedAssigned) do return none
  let xs := abs.getAppArgs
  if ← pure (isDistinctFVars xs) <&&> xs.allM fun x => return !(← isRigidFVar hole x) then
    unless xs.isEmpty do stopWaiting hole
    return none
  for h : i in [0:xs.size] do
    if xs[i].isFVar || !xs[i].hasFVar then continue
    if let some p ← HolePattern.add? hole {} { arg := i } xs[i] then
      if p.keys.isEmpty then continue
    if let some g ← generalizeHoleArg? goal info xs i then return some g
  let r? := (← waitingHolesExt.getState)[hole]?
  let some p ← holePattern? hole xs
    | if r?.isSome then
        throwError "distill: the run postpones a hole at closed keys, and a goal reaches the hole at \
          the open arguments {xs}"
      return none
  let some (doms, β, clause) ← mkClause? hole xs p | return none
  if p.keys.isEmpty then
    stopWaiting hole
    hole.assign (← mkHoleValue doms clause.body)
    return some (← setAbs goal info (← mkAppNS clause.cell (p.vars.map (·.2))))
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
      r := { r with clauses := r.clauses.push clause }
      pure (r.clauses.size - 1, (← p.test clause.hetero xs).2)
  let c := r.clauses[idx]!
  let cell ← mkAppNS c.cell (← c.pat.vars.mapM fun (path, _) => do shareCommon (← path.read xs))
  let e ← mkFreshExprSyntheticOpaqueMVar
    (← shareCommon (← mkAppNS (← mkConstS ``Eq [← Sym.getLevel r.β]) #[r.β, abs, cell]))
  let visit : HoleVisit :=
    { args := xs, idx, cell, proof := e.mvarId!, negs, pos, prog := info.prog, specs }
  waitingHolesExt.modifyState (·.insert hole { r with visits := r.visits.push visit })
  trace[Elab.Tactic.Do.vcgen] "waiting hole {mkMVar hole} at {xs}: clause {idx}"
  let info := { info with args := info.args.set! (WRPApp.progIdx + 1) abs }
  return some (← rewriteProg goal info cell e (WRPApp.progIdx + 1))

/-- A proof of `a = b` for programs of type `β`, by reflexivity after the simp set of the run. The
unification can assign the open metavariables of `b`. -/
def proveProgEq? (specs : SpecTheorems) (β a b : Expr) : VCGenM (Option Expr) := do
  let u ← Sym.getLevel β
  if ← isDefEqS b a then return some (mkApp2 (mkConst ``Eq.refl [u]) β b)
  let simp (e : Expr) : VCGenM (Expr × Expr) := do
    match ← runSimp { specs } Sym.Simp.simp e with
    | .rfl .. => return (e, mkApp2 (mkConst ``Eq.refl [u]) β e)
    | .step e' h .. => return (← shareCommon e', h)
  let (a', ha) ← simp a
  let (b', hb) ← simp b
  unless ← isDefEqS b' a' do return none
  return some (mkApp6 (mkConst ``Eq.trans [u]) β a b' b ha (mkApp4 (mkConst ``Eq.symm [u]) β b b' hb))

/-- Close the holes that still wait, and prove the equations of the goals of the holes that a pattern
without a key defined. A goal that stops without a spec leaves an open metavariable in its program, and
the equation assigns it. -/
def closeWaitingHoles : VCGenM Unit := do
  for (hole, r) in (← waitingHolesExt.getState) do closeWaitingHole hole r
  for (hole, r) in (← definedHolesExt.getState) do
    resolveDelayedHoles (mkMVar hole)
    for v in r.visits do
      v.proof.withContext do
      resolveDelayedHoles v.cell
      let cell ← instantiateMVarsS v.cell
      let inst ← reduceCtorProjs (← instantiateMVarsS (← mkAppNS (← shareCommon (mkMVar hole)) v.args))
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
`?h xs := ?b` take the context of `?h` extended by the new variables of `xs`, the scope of a solution of
the pattern `?h xs`. The variables `xs` keep the order of the goal's context, by which `Sym` decides the scope of a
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
    if lctx.contains xd.fvarId then continue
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

/-! ## The hole of the statement and new holes -/

/-- Unseal the abstract program hole of a `Refinement` goal, so that rule application can assign
it. Returns the hole. -/
def unsealAbstractHole (goal : MVarId) : MetaM (Option MVarId) := do
  let target := (← instantiateMVars (← goal.getType)).headBeta
  unless target.isAppOfArity ``Distillery.Refinement 23 do return none
  let .mvar mvarId := target.getAppArgs[14]!.getAppFn | return none
  if (← mvarId.getDecl).kind matches .syntheticOpaque then
    mvarId.setKind .natural
  return some mvarId

/-- Restore the local context of the hole, and check that the synthesized program uses only the
free variables of that context. The unassigned metavariables of the program, which the run
emitted as sealed goals, take the same context. -/
def checkHoleScope (hole : MVarId) (decl : MetavarDecl) : MetaM Unit := do
  resolveDelayedHoles (mkMVar hole)
  let restore (mv : MVarId) := modifyMCtx (·.modifyExprMVarDecl mv fun d =>
    { d with lctx := decl.lctx, localInstances := decl.localInstances })
  restore hole
  let val ← instantiateMVars (mkMVar hole)
  let outOfScope (e : Expr) := (e.find? fun e => e.isFVar && !decl.lctx.contains e.fvarId!).isSome
  if outOfScope val then
    throwRunVariable val
  for mv in ← getMVars val do
    if outOfScope (← instantiateMVars (← mv.getType)) then
      throwError "distill: a hole of the synthesized abstract program has a type that mentions a \
        variable that the run introduced"
    restore mv

/-- Strategy 9b: introduce the witness of `pre ⊑ (⨆ x, f x) s₁ … sₙ` or `pre ⊑ ∃ x, f x` as a fresh hole
`?x` in the goal's context. The goal continues as `pre ⊑ f ?x s₁ … sₙ`. -/
def rhsWitness? (goal : MVarId) (pre rhs : Expr) : VCGenM (Option MVarId) := do
  let args := rhs.getAppArgs
  let sup := rhs.isAppOf ``Lean.Order.iSup && args.size ≥ 4
  unless sup || rhs.isAppOfArity ``Exists 2 do return none
  let ι := args[if sup then 2 else 0]!
  let f := args[if sup then 3 else 1]!
  let ss := args.extract (if sup then 4 else 2)
  let x ← shareCommon (← mkFreshExprMVar ι)
  let fx ← betaS f (#[x] ++ ss)
  let target ← goal.getType
  let relArgs := target.getAppArgs
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppNS target.getAppFn (relArgs.set! 3 fx))
  let us := rhs.getAppFn.constLevels!
  if sup then
    let le := mkAppN (mkConst ``le_iSup us) (#[args[0]!, args[1]!, ι, f, x] ++ ss)
    goal.assign (mkAppN (mkConst ``PartialOrder.rel_trans target.getAppFn.constLevels!)
      #[relArgs[0]!, relArgs[1]!, pre, fx, rhs, g, le])
  else
    goal.assign (mkApp5 (mkConst ``le_exists_of_le us) ι pre f x g)
  return some g.mvarId!

/-! ## Given abstract programs -/

/-- Reduce the head of `e` with `reduceHead?`. A `match` on a pair variable `c` reduces by the η rule
of pairs to its alternative at the kernel projections of `c`, which become `c.1` and `c.2`. -/
def reduceHeadFold? (e : Expr) : VCGenM (Option Expr) := do
  let some e' ← reduceHead? e | return none
  unless e.getAppFn.isConst && (e'.find? (·.isProj)).isSome do return some e'
  return some (← shareCommonInc (← Sym.foldProjs e'))

/-- Reduce the head of a given abstract program, and substitute the `let` and `have` at its head. The
abstract program `have i := a.1; if i < n then …` becomes `if a.1 < n then …`. -/
def wpReduceAbs? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := do
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let abs' ← match abs.getAppFn with
    | .mvar _ => return none
    | .letE _ _ val body _ => mkAppRevS (← Sym.instantiateRevBetaS body #[val]) abs.getAppRevArgs
    | _ =>
      let some abs' ← reduceHeadFold? abs | return none
      pure abs'
  return some (← setAbs goal info abs')

end Distillery.Tactic.Distill
