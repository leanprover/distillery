module

public import Distillery.Tactic.Distill.Shim
public import Distillery.Tactic.Distill.Holes
public import Lean.Elab.Tactic.Do.VCGen.Split
import Lean.Meta.Match.MatchEqs
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.InferType
import Lean.Meta.Sym.InstantiateMVarsS
import Lean.Meta.Sym.InstantiateS

/-!
# Splits of both programs

The split rule of `RuleConstruction` splits the concrete and the abstract program on one condition or
one list of discriminants. This module holds the parts of a split that concern the abstract program:

- `withAbstractBranches` gives the rule the abstract split over fresh branches.
- `wpAbstractCond?` abstracts a condition that mentions a variable of the run.
- `wpMatchChain?` rewrites a matcher with closed patterns into `dite`s, whose conditions
  `wpAbstractCond?` abstracts.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

/-- The abstract program of a two-sided split: the split of the concrete program `abstractInfo`
over fresh abstract branches of type `aTy`, which `k` receives as free variables. A matcher splits
on its discriminants into fresh abstract alternatives. A matcher that eliminates only into `Prop`
keeps the abstract program `a`. -/
def withAbstractBranches {α : Type} [Inhabited α] (abstractInfo : Lean.Elab.Tactic.Do.SplitInfo) (aTy a : Expr)
    (k : Expr → Array Expr → MetaM α) : MetaM α := do
  let u ← getLevel aTy
  match abstractInfo with
  | .ite e =>
    withLocalDeclD `at aTy fun bt => withLocalDeclD `ae aTy fun ae =>
      k (mkApp5 (mkConst ``ite [u]) aTy (e.getArg! 1) (e.getArg! 2) bt ae) #[bt, ae]
  | .dite e =>
    let c := e.getArg! 1
    let tTy ← mkArrow c aTy
    let eTy ← mkArrow (mkNot c) aTy
    withLocalDeclD `at tTy fun bt => withLocalDeclD `ae eTy fun ae =>
      k (mkApp5 (mkConst ``dite [u]) aTy c (e.getArg! 2) bt ae) #[bt, ae]
  | .cond e =>
    withLocalDeclD `at aTy fun bt => withLocalDeclD `ae aTy fun ae =>
      k (mkApp4 (mkConst ``cond [u]) aTy (e.getArg! 1) bt ae) #[bt, ae]
  | .matcher m =>
    -- The same matcher over the same discriminants, into the abstract program type, with one fresh
    -- abstract alternative over the pattern variables of each concrete alternative.
    let some uPos := m.uElimPos? | k a #[]
    let motive ← lambdaTelescope m.motive fun ys _ => mkLambdaFVars ys aTy
    let altTypes ← (m.alts.zip m.altNumParams).mapM fun (alt, n) => do
      forallBoundedTelescope (← inferType alt) (some n) fun zs _ => mkForallFVars zs aTy
    withLocalDeclsDND (altTypes.mapIdx fun i t => ((`alt).appendIndexAfter (i + 1), t)) fun alts =>
      k { m with matcherLevels := m.matcherLevels.set! uPos u, motive, alts }.toExpr alts

/-- The `dite` chain of a matcher `m` on one discriminant whose alternatives have closed patterns
`p₁, …, pₙ`, and at most a final alternative whose pattern is a variable. For
`match d with | 0 => A | 1 => B | x => C x`, with the alternatives `alts = #[a₁, a₂, a₃]`, `rhs` is
`fun ps T d alts => if h : d = 0 then a₁ () else if h : d = 1 then a₂ () else a₃ d`, and `proof`
proves `m ps (fun _ => T) d alts = rhs ps T d alts`. The parameters of `m` are `ps`, and its constant
motive returns `T`. Without a final variable pattern, the last alternative is the last `else`. The
`dite`s decide by `Classical.propDecidable`. Both terms abstract the level parameters
`levelParams` of `m`. -/
structure MatchChain where
  levelParams : List Name
  rhs : Expr
  proof : Expr
  deriving Inhabited

/-- The equation `eqn` of a matcher at the universe levels `us`, the parameters `ps`, the motive
`motive` and the alternatives `alts`: the pattern of its alternative and the proof of the equation.
The pattern variable of the alternative, if any, becomes `z?`. The hypotheses `hyps` prove the
overlap hypotheses of the equation. -/
def matchEqnInstance (eqn : Name) (us : List Level) (ps : Array Expr) (motive : Expr)
    (alts : Array Expr) (z? : Option Expr) (hyps : Array Expr) : MetaM (Option (Expr × Expr)) := do
  let eqnC := mkConst eqn us
  let (mvs, _, ty) ← forallMetaTelescope (← inferType eqnC)
  let some (_, lhs, _) := ty.eq? | return none
  let args := lhs.getAppArgs
  unless args.size == ps.size + 2 + alts.size do return none
  for (a, b) in args.zip (ps ++ #[motive]) ++ (args.extract (ps.size + 2)).zip alts do
    unless ← isDefEq a b do return none
  let pat := args[ps.size + 1]!
  if let some z := z? then
    unless pat.isMVar && (← isDefEq pat z) do return none
  for mv in mvs do
    let mv := mv.mvarId!
    if ← mv.isAssigned then continue
    let mvTy ← mv.getType
    let some h ← hyps.findM? fun h => do isDefEq (← inferType h) mvTy | return none
    mv.assign h
  let pat ← instantiateMVars pat
  let prf ← instantiateMVars (mkAppN eqnC mvs)
  if pat.hasExprMVar || prf.hasExprMVar then return none
  return some (pat, prf)

/-- The `MatchChain` of the matcher `matcherName`, if it has one discriminant without an equation
name, closed patterns, and at most a final variable pattern. The equation of a closed pattern `pᵢ`
proves the branch `h : d = pᵢ`. The equation of the variable pattern proves the last branch, with
the negated conditions of the earlier branches as its overlap hypotheses. Without a variable
pattern, the matcher eliminates `d` into `Prop` for the last branch: the alternative of `pⱼ` with
`j < n` contradicts the negated condition `¬ pⱼ = pⱼ`, and the alternative of `pₙ` is its equation. -/
def mkMatchChain (matcherName : Name) : MetaM (Option MatchChain) := do
  let some info ← getMatcherInfo? matcherName | return none
  let some uPos := info.uElimPos? | return none
  let n := info.altInfos.size
  unless info.numDiscrs == 1 && info.discrInfos.all (·.hName?.isNone) && n > 0 do return none
  let catchAll := info.altInfos[n - 1]!.numFields == 1
  for i in [:n] do
    let a := info.altInfos[i]!
    unless (a.numFields == 0 && a.hasUnitThunk) || (i + 1 == n && catchAll) do return none
  let cinfo ← getConstInfo matcherName
  let lps := cinfo.levelParams
  let us := lps.map mkLevelParam
  let us0 := us.set uPos Level.zero
  let eqns := (← Match.getEquationsFor matcherName).eqnNames
  unless eqns.size == n do return none
  forallBoundedTelescope cinfo.type info.numParams fun ps mty => do
  let .forallE _ (.forallE _ D _ _) _ _ := mty | return none
  withLocalDeclD `T (mkSort us[uPos]!) fun T => do
  withLocalDeclD `d D fun d => do
  let unit := mkConst ``Unit.unit
  let altTys ← info.altInfos.mapM fun a =>
    if a.numFields == 0 then mkArrow (mkConst ``Unit) T else mkArrow D T
  withLocalDeclsDND (altTys.mapIdx fun i t => ((`alt).appendIndexAfter (i + 1), t)) fun alts => do
  let motive := mkLambda `x .default D T
  let lhsOf (z : Expr) := mkAppN (mkConst matcherName us) (ps ++ #[motive, z] ++ alts)
  -- The closed patterns, with their equations.
  let mut pats := #[]
  let mut eqPrfs := #[]
  for i in [:if catchAll then n - 1 else n] do
    let some (p, prf) ← matchEqnInstance eqns[i]! us ps motive alts none #[] | return none
    pats := pats.push p
    eqPrfs := eqPrfs.push prf
  let rhsN := if catchAll then mkApp alts[n - 1]! d else mkApp alts[n - 1]! unit
  -- The proof of `lhsOf d = rhsN` under the negated conditions `hnegs` of the earlier branches.
  let lastProof (hnegs : Array Expr) : MetaM (Option Expr) := do
    if catchAll then
      return (← matchEqnInstance eqns[n - 1]! us ps motive alts (some d) hnegs).map (·.2)
    -- Without a variable pattern, eliminate `d` by the matcher into `Prop`, with the motive
    -- `fun z => ¬ z = p₁ → … → lhsOf z = rhsN`.
    let negTys (z : Expr) : MetaM (Array Expr) :=
      (pats.extract 0 (n - 1)).mapM fun p => return mkNot (← mkEq z p)
    let motiveP ← withLocalDeclD `z D fun z => do
      withLocalDeclsDND ((← negTys z).map (`h, ·)) fun hs => do
      mkLambdaFVars #[z] (← mkForallFVars hs (← mkEq (lhsOf z) rhsN))
    let mut altsP := #[]
    for j in [:n] do
      let pj := pats[j]!
      let some alt ← withLocalDeclD `u (mkConst ``Unit) fun u => do
          withLocalDeclsDND ((← negTys pj).map (`h, ·)) fun hs => do
          let goalTy ← mkEq (lhsOf pj) rhsN
          let body? ← if j + 1 == n then
              pure <| (← matchEqnInstance eqns[j]! us ps motive alts none hs).map (·.2)
            else
              pure <| some (← mkFalseElim goalTy (mkApp hs[j]! (← mkEqRefl pj)))
          body?.mapM (mkLambdaFVars (#[u] ++ hs))
        | return none
      altsP := altsP.push alt
    return some <| mkAppN (mkConst matcherName us0) (ps ++ #[motiveP, d] ++ altsP ++ hnegs)
  -- The chain from the last alternative back to the first, under the negated conditions `hnegs`.
  let conds ← (pats.extract 0 (n - 1)).mapM (mkEq d)
  withLocalDeclsDND (conds.map (`h, mkNot ·)) fun hnegs => do
  let some prfN ← lastProof hnegs | return none
  let mut rhs := rhsN
  let mut prf := prfN
  for i' in [:n - 1] do
    let i := n - 2 - i'
    let c := conds[i]!
    let rhsT := mkApp alts[i]! unit
    let inst := mkApp (mkConst ``Classical.propDecidable) c
    let tFn ← withLocalDeclD `h c fun h => mkLambdaFVars #[h] rhsT
    let e ← mkLambdaFVars #[hnegs[i]!] rhs
    let hdE := mkAppN (mkConst ``dite_eq_right [us[uPos]!]) #[c, inst, hnegs[i]!, T, tFn, e]
    let neg ← mkLambdaFVars #[hnegs[i]!] (← mkEqTrans prf (← mkEqSymm hdE))
    rhs := mkApp5 (mkConst ``dite [us[uPos]!]) T c inst tFn e
    let pos ← withLocalDeclD `h c fun h => do
      let ctx ← withLocalDeclD `z D fun z => do mkLambdaFVars #[z] (← mkEq (lhsOf z) rhsT)
      let hT ← mkEqMPR (← mkCongrArg ctx h) eqPrfs[i]!
      let hdT := mkAppN (mkConst ``dite_eq_left [us[uPos]!]) #[c, inst, h, T, tFn, e]
      mkLambdaFVars #[h] (← mkEqTrans hT (← mkEqSymm hdT))
    prf := mkApp4 (mkConst ``Classical.byCases) c (← mkEq (lhsOf d) rhs) pos neg
  check prf
  unless ← isDefEq (← inferType prf) (← mkEq (lhsOf d) rhs) do return none
  let xs := ps ++ #[T, d] ++ alts
  return some { levelParams := lps, rhs := ← mkLambdaFVars xs rhs, proof := ← mkLambdaFVars xs prf }

/-- The `MatchChain`s of the matchers that the run has seen. -/
initialize matchChainExt : SymExtension (Std.HashMap Name (Option MatchChain)) ←
  registerSymExtension (pure {})

/-- Cached version of `mkMatchChain`. Cache key: the matcher name. -/
def mkMatchChainCached (matcherName : Name) : VCGenM (Option MatchChain) := do
  if let some chain := (← matchChainExt.getState)[matcherName]? then return chain
  let chain ← liftMetaM <| withNewMCtxDepth <| mkMatchChain matcherName
  let chain ← chain.mapM fun c => return { c with
    rhs := ← shareCommon c.rhs, proof := ← shareCommon c.proof }
  matchChainExt.modifyState (·.insert matcherName chain)
  return chain

/-- Strategy 11a: rewrite a matcher whose discriminant `d` mentions a variable outside the context of
the abstract hole, such as a value that the run read from the concrete state, into a chain of
`dite`s (`mkMatchChain`). The matcher has one discriminant, a motive that does not depend on it, no
equation name of it, closed patterns `pᵢ`, and at most a final variable pattern:
`match d with | 0 => A | 1 => B | x => C x` becomes
`if h : d = 0 then A else if h : d = 1 then B else C d`. The equations of the matcher prove the
rewrite. Then `wpAbstractCond?` abstracts each condition `d = pᵢ` under the relations of the value
solver, such as `w = 0#8` to `n = 0` for a word `w` with the number `n`. A matcher outside this
class stays as it is. -/
def wpMatchChain? (goal : MVarId) (info : WRPApp) : VCGenM (Option MVarId) := goal.withContext do
  let prog := info.prog
  let some m ← liftMetaM <| Meta.matchMatcherApp? prog | return none
  unless m.discrs.size == 1 && m.remaining.isEmpty do return none
  let some outside ← outsideHole? info | return none
  let d := m.discrs[0]!
  unless outside d do return none
  let .lam _ _ T _ := m.motive | return none
  if T.hasLooseBVars then return none
  let some chain ← mkMatchChainCached m.matcherName | return none
  let us := m.matcherLevels.toList
  let args := m.params ++ #[← shareCommon T, d] ++ m.alts
  let rhs ← shareCommon (chain.rhs.instantiateLevelParams chain.levelParams us)
  let prog' ← instantiateRevBetaS (args.foldl (fun e _ => e.bindingBody!) rhs) args
  let hprog := mkAppN (chain.proof.instantiateLevelParams chain.levelParams us) args
  trace[Elab.Tactic.Do.vcgen] "match chain: {prog'}"
  return some (← rewriteProg goal info prog' hprog)

/-- Strategy 11a: abstract the condition of an `ite`, `dite` or `cond`, or a discriminant of a
matcher, that mentions a variable outside the context of the abstract hole, such as a value that the
run read from the concrete state. The value solver gives the abstract value `ad` with `d = ad` under
the relation `Eq`, and the concrete program is rewritten to split on `ad`, so the split of
`wpMatch?` gives the abstract program a condition in the hole's context. If the abstract program is
a given split of the same kind with another condition `ad`, the value solver proves `d = ad`. For the
entry `PureRefinement bc ba True Eq`, the programs `if bc < n then …` and `if ba < n then …` then
split on `ba < n`. The concrete `if` also takes the `Decidable` instance of the given `if`. The guards of the solution are verification conditions. A matcher whose motive depends on its discriminants, or
that names an equation of a discriminant, stays as it is. -/
def wpAbstractCond? (scope : Scope) (goal : MVarId) (info : WRPApp) :
    VCGenM (Option (List MVarId)) :=
    goal.withContext do
  let prog := info.prog
  let isIte := prog.isAppOfArity ``ite 5
  let isDite := prog.isAppOfArity ``dite 5
  let isCond := prog.isAppOfArity ``cond 4
  let abs ← instantiateMVarsIfMVarAppS info.abs
  let outside? ← outsideHole? info
  if outside?.isNone then
    unless prog.getAppFn.isConst && abs.getAppFn.isConstOf prog.getAppFn.constName! &&
      abs.getAppNumArgs == prog.getAppNumArgs do return none
  let abstracts (i : Nat) : VCGenM Bool := do
    let d := prog.getArg! i
    if let some outside := outside? then return outside d
    let ad := abs.getArg! i
    if d.hasExprMVar || ad.hasExprMVar then return false
    unless ← isDefEqS (← Sym.inferType d) (← Sym.inferType ad) do return false
    if isIte || isDite then
      -- The split decides both conditions by one instance.
      return !((← isDefEqS d ad) && (← isDefEqS (prog.getArg! 2) (abs.getArg! 2)))
    return !(← isDefEqS d ad)
  -- The position of the abstracted argument: the condition, or the first discriminant of a matcher
  -- whose motive does not depend on the discriminants.
  let mut idx? : Option Nat := none
  let mut optional := false
  if isIte || isDite || isCond then
    idx? := some 1
    if let some outside := outside? then optional := !outside (prog.getArg! 1)
  else if let some m ← liftMetaM <| Meta.matchMatcherApp? prog then
    let independent ← liftMetaM <| Meta.lambdaTelescope m.motive fun ys body =>
      pure (ys.size == m.discrs.size && !body.hasAnyFVar (ys.map (·.fvarId!)).contains)
    if independent && m.discrInfos.all (·.hName?.isNone) then
      let off := m.params.size + 1
      idx? ← (List.range m.discrs.size).findSomeM? fun i => do
        return if ← abstracts (off + i) then some (off + i) else none
  let some idx := idx? | return none
  let d := prog.getArg! idx
  unless optional || (← abstracts idx) do return none
  let T ← Sym.inferType d
  let l ← Sym.getLevel T
  let v := l.dec.getD Level.zero
  let ad ← if outside?.isSome then shareCommon (← mkFreshExprMVar T) else pure (abs.getArg! idx)
  let eqT ← mkAppNS (← mkConstS ``Eq [l]) #[T]
  let gTy ← mkAppNS (← mkConstS ``Distillery.PureRefinement [v, v])
    #[T, T, d, ad, ← mkConstS ``True, eqT]
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon gTy)
  let same ← pure outside?.isNone <&&> isDefEqS d ad
  let vcs ← if same then
      g.mvarId!.assign (mkLambda `h .default (mkConst ``True) (mkApp2 (mkConst ``Eq.refl [l]) T d))
      pure []
    else if optional then
      let saved ← (saveState : MetaM Meta.SavedState)
      try solvePureRefinement scope scope.pureEnv g.mvarId!
      catch _ => (saved.restore : MetaM Unit); return none
    else solvePureRefinement scope scope.pureEnv g.mvarId!
  let ad ← instantiateMVarsS ad
  if outside?.any (· ad) || ad.hasExprMVar || (ad == d && !same) then return none
  -- `hc : d = ad`
  let hc := mkApp g (mkConst ``True.intro)
  let fn := prog.getAppFn
  let w ← Sym.getLevel (← Sym.inferType prog)
  let args := prog.getAppArgs
  let (prog', hprog) ← if !(isIte || isDite) then do
      -- `cond` and matchers: replace the argument by `congrArg`.
      let prog' ← mkAppNS fn (args.set! idx ad)
      let progTy ← Sym.inferType prog
      let motive := mkLambda `z .default T (mkAppN fn (args.set! idx (mkBVar 0)))
      pure (prog', mkApp6 (mkConst ``congrArg [l, ← Sym.getLevel progTy]) T progTy d ad motive hc)
    else do
      let α := args[0]!
      let inst ← if outside?.isSome then mkAppNS (← mkConstS ``Classical.propDecidable) #[ad]
        else pure (abs.getArg! 2)
      if isIte then
        let prog' ← mkAppNS fn #[α, ad, inst, args[3]!, args[4]!]
        let rflT := mkLambda `h .default ad (mkApp2 (mkConst ``Eq.refl [w]) α args[3]!)
        let rflE := mkLambda `h .default (mkNot ad) (mkApp2 (mkConst ``Eq.refl [w]) α args[4]!)
        pure (prog', mkAppN (mkConst ``ite_congr [w])
          #[α, d, ad, args[3]!, args[4]!, args[3]!, args[4]!, args[2]!, inst, hc, rflT, rflE])
      else do
        -- `dite d t e` becomes `dite ad (fun h => t (hc ▸ h)) (fun h => e (hc ▸ h))`.
        let notD ← mkAppNS (← mkConstS ``Not) #[d]
        let notAd ← mkAppNS (← mkConstS ``Not) #[ad]
        let hNot := mkApp6 (mkConst ``congrArg [1, 1]) (mkSort 0) (mkSort 0) d ad (mkConst ``Not) hc
        let castT ← shareCommon (mkApp4 (mkConst ``Eq.mpr [0]) d ad hc (mkBVar 0))
        let castE ← shareCommon (mkApp4 (mkConst ``Eq.mpr [0]) notD notAd hNot (mkBVar 0))
        let t' ← mkLambdaS `h .default ad (← mkAppS args[3]! castT)
        let e' ← mkLambdaS `h .default notAd (← mkAppS args[4]! castE)
        let prog' ← mkAppNS fn #[α, ad, inst, t', e']
        let rflT := mkLambda `h .default ad (mkApp2 (mkConst ``Eq.refl [w]) α (mkApp t' (mkBVar 0)))
        let rflE := mkLambda `h .default notAd (mkApp2 (mkConst ``Eq.refl [w]) α (mkApp e' (mkBVar 0)))
        pure (prog', mkAppN (mkConst ``dite_congr [w])
          #[d, ad, α, args[2]!, inst, args[3]!, t', args[4]!, e', hc, rflT, rflE])
  let g' ← rewriteProg goal info prog' hprog
  trace[Elab.Tactic.Do.vcgen] "abstract condition: {d} ↦ {ad}"
  return some (g' :: vcs)

end Distillery.Tactic.Distill
