import Lean.Elab.Tactic.VCGen.Frontend
import Distillery.Tactic.Distill.Driver
import Distillery.Tactic.Distill.SetsInit

/-!
# The `distill` tactic

`distill` runs the forked worklist on a goal `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`. The `wrp` goals use the
`@[distill]` database, and the `wp` goals use the `@[spec]` database. A natural metavariable in
`a` is a synthesis hole.

The arguments follow core `vcgen`: the configuration `(stepLimit := n)`, `+debug` and the other
options of `vcgen`, the list `[...]`, `until p`, `invariants`, the clause `simp [...]` and
`with g`. The list gives each scope its specs as `vcgen [...]` does. An entry is a spec of the
`wrp` goals if it is a `Refinement` or `pre ⊑ wrp …` spec, and a spec of the `wp` goals if it is a
`Triple` or `pre ⊑ wp …` spec. Every other entry is a simp lemma of both scopes: a definition `f`
unfolds, and an equation `h : l = r` rewrites the program `l` to `r`. `-foo` erases a spec, and `*`
adds every local hypothesis. `until p` stops the run at the first goal whose concrete program
matches `p`. As for `vcgen`, the tactic `distill … with g` runs the `grind` step
`distill … <;> g`, and `distill` is also a `grind` step of `sym => …` blocks.
-/

open Lean Meta Elab Tactic Sym

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic Lean.Elab.Tactic.VCGen Lean.Parser.Tactic

open Lean.Elab.Tactic.VCGen.SpecAttr

register_option distill.maxExponent : Nat := {
  defValue := 16
  descr := "the largest exponent `n` for which the `simp` step of `distill` evaluates a power `a ^ n` \
    of literals"
}

syntax (name := distillTac) "distill" optConfig
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  (&" until " term)?
  (invariantAlts)?
  (colGt &" simp" " [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "]")?
  (&" with " vcgenDischarge)? : tactic

namespace Grind

syntax (name := distillTac) "distill" optConfig
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  (&" until " term)?
  (invariantAlts)?
  (colGt &" simp" " [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "]")? : grind

end Grind

/-- Unseal the abstract program hole of a `Refinement` goal, so that rule application can assign
it. Returns the hole. -/
def unsealAbstractHole (goal : MVarId) : MetaM (Option MVarId) := do
  let target := (← instantiateMVars (← goal.getType)).headBeta
  unless target.isAppOfArity ``Distillery.Refinement 23 do return none
  let .mvar mvarId := target.getAppArgs[14]!.getAppFn | return none
  if (← mvarId.getDecl).kind matches .syntheticOpaque then
    mvarId.setKind .natural
  return some mvarId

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
        let b ← instantiateMVars (mkMVar d.mvarIdPending)
        let val ← withLCtx' (← d.mvarIdPending.getDecl).lctx (mkLambdaFVars d.fvars b)
        modifyMCtx fun mctx => { mctx with dAssignment := mctx.dAssignment.erase mv }
        mv.assign val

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
    throwError "distill: the synthesized abstract program mentions a variable that the run \
      introduced, such as the concrete state:{indentExpr val}"
  for mv in ← getMVars val do
    if outOfScope (← instantiateMVars (← mv.getType)) then
      throwError "distill: a hole of the synthesized abstract program has a type that mentions a \
        variable that the run introduced"
    restore mv

/-- Close every table of the synthesized program: the chain `(k₁, b₁) :: … :: ?rest` that the run
built one cell per key ends with `?rest := []`. -/
def closeTables (hole : MVarId) : MetaM Unit := do
  for mv in ← getMVars (← instantiateMVars (mkMVar hole)) do
    let ty ← instantiateMVars (← mv.getType)
    if ty.isAppOfArity ``Distillery.Table 2 then
      let #[κ, β] := ty.getAppArgs | continue
      mv.assign (mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0, 0]) κ β))
    else if ty.isAppOfArity ``List 1 && ty.appArg!.isAppOfArity ``Prod 2 then
      mv.assign (mkApp (mkConst ``List.nil [0]) ty.appArg!)

def elabProofArg (term : Syntax) : TermElabM (Option (Array Name × Expr)) :=
  Term.withoutModifyingElabMetaStateWithInfo <| withRef term do
    let e ← Term.elabTerm term .none
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let e ← instantiateMVars e
    if e.hasSyntheticSorry then
      return none
    let e := e.eta
    if e.hasMVar then
      let r ← abstractMVars e
      return some (r.paramNames, r.expr)
    else
      return some (#[], e)

def runTacticM (x : TacticM α) (goals : List MVarId := []) : TermElabM α :=
  x.run { elaborator := `distill } |>.run' { goals }

def mkContext (lemmas : Syntax) (goal : MVarId) (ignoreStarArg := false) :
    TermElabM (Scope × Scope) := do
  let mut specThms ← getDistillSpecTheorems
  let mut coreSpecThms ← getSpecTheorems
  let mut simpStuff := #[]
  let mut simpTermThms : Array SimpTheorem := #[]
  let mut starArg := false
  for arg in lemmas[1].getSepArgs do
    if arg.getKind == ``simpErase then
      let mut erased := false
      try
        if let some fvar ← Term.isLocalIdent? arg[1] then
          if let some specThm ← mkSpecTheoremFromLocal fvar.fvarId! then
            specThms := specThms.erase specThm.proof
            erased := true
          else if let some specThm ← SpecAttr.mkSpecTheoremFromLocal fvar.fvarId! then
            coreSpecThms := coreSpecThms.erase specThm.proof
            erased := true
        else
          let id := arg[1]
          let .ok declName ← observing (realizeGlobalConstNoOverloadWithInfo id)
            | withRef id <| throwUnknownConstant id.getId.eraseMacroScopes
          for proof in (← specEraseProofs declName) do
            specThms := specThms.erase proof
            coreSpecThms := coreSpecThms.erase proof
            erased := true
      catch _ => pure ()
      unless erased do
        simpStuff := simpStuff.push ⟨arg⟩
    else if arg.getKind == ``simpLemma then
      unless arg[0].isNone && arg[1].isNone do
        simpStuff := simpStuff.push ⟨arg⟩
        continue
      let term := arg[2]
      match ← Term.withoutCheckDeprecated (Term.resolveId? term (withInfo := true)) <|>
          Term.elabCDotFunctionAlias? ⟨term⟩ with
      | some (.const declName _) =>
        try
          if let some thm ← mkSpecTheoremFromConst declName explicitSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← SpecAttr.mkSpecTheoremFromConst declName explicitSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
          else
            throwError "not a spec theorem"
          withRef term <| Term.checkDeprecatedCore declName
        catch _ =>
          simpStuff := simpStuff.push ⟨arg⟩
      | some (.fvar fvar) =>
        try
          if let some thm ← mkSpecTheoremFromLocal fvar explicitSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← SpecAttr.mkSpecTheoremFromLocal fvar explicitSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
          else
            throwError "not a spec theorem"
        catch _ =>
          simpStuff := simpStuff.push ⟨arg⟩
      | _ =>
        if let some (levelParams, proof) ← elabProofArg term then
          if let some thm ← mkSpecTheoremFromStx term proof explicitSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← SpecAttr.mkSpecTheoremFromStx term proof explicitSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
          else
            let thms ← mkSimpTheoremFromExpr (.stx (← mkFreshId) arg) levelParams proof
            simpTermThms := simpTermThms ++ thms
    else if arg.getKind == ``simpStar then
      starArg := true
      simpStuff := simpStuff.push ⟨arg⟩
    else
      throwUnsupportedSyntax
  let stx ← `(tactic| simp +unfoldPartialApp -zeta [$(Syntax.TSepArray.ofElems simpStuff),*])
  let res ← runTacticM (goals := [goal]) <| mkSimpContext stx.raw (eraseLocal := false)
    (simpTheorems := pure {}) (ignoreStarArg := ignoreStarArg)
  let mut simpThms := res.ctx.simpTheorems[0]?.getD {}
  for thm in simpTermThms do
    simpThms := simpThms.addSimpTheorem thm
  if starArg && !ignoreStarArg then
    let fvars ← getPropHyps
    for fvar in fvars do
      unless specThms.isErased (.local fvar) || coreSpecThms.isErased (.local fvar) do
        try
          if let some thm ← mkSpecTheoremFromLocal fvar starSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← SpecAttr.mkSpecTheoremFromLocal fvar starSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
        catch _ => continue
  return ({ specs := ← addSimpSpecs specThms simpThms },
    { specs := ← addSimpSpecs coreSpecThms simpThms })

def warnIgnoredConfig (config : Do.VCGen.Config) : MetaM Unit := do
  let default : Do.VCGen.Config := {}
  if config.leave != default.leave then
    logWarning "distill: the `leave` config option is currently ignored."
  if config.trivial != default.trivial then
    logWarning "distill: the `trivial` config option is currently ignored."

def elabSimpTheorems (args : Array Syntax) : TermElabM Sym.Simp.Theorems := do
  let mut thms ← distillSimpExt.getTheorems
  for arg in args do
    if arg.getKind == ``simpErase then
      throwErrorAt arg "`distill simp [...]` cannot erase a theorem"
    else if arg.getKind == ``simpStar then
      for fvar in ← getPropHyps do
        thms := thms.insert (← Sym.Simp.mkTheoremFromExpr (mkFVar fvar))
    else if arg.getKind == ``simpLemma then
      unless arg[0].isNone && arg[1].isNone do
        throwErrorAt arg "`distill simp [...]` takes no `←`, `↑` or `↓` modifier"
      let term := arg[2]
      match ← Term.resolveId? term (withInfo := true) <|> Term.elabCDotFunctionAlias? ⟨term⟩ with
      | some (.const declName _) =>
        for thm in ← Sym.Simp.mkTheoremsFromDecl declName do
          thms := thms.insert thm
      | some (.fvar fvar) =>
        thms := thms.insert (← Sym.Simp.mkTheoremFromExpr (mkFVar fvar))
      | _ =>
        let some (levelParams, proof) ← elabProofArg term | continue
        unless levelParams.isEmpty do
          throwErrorAt term "`distill simp [...]` takes no universe-polymorphic proof term"
        thms := thms.insert (← Sym.Simp.mkTheoremFromExpr proof)
    else
      throwUnsupportedSyntax
  return thms

open Lean.Parser.Tactic in
def parseInvariantMap (stx : Syntax) :
    TermElabM (Option (Std.HashMap Nat Syntax)) := do
  let some altsStx := stx.getOptional? | return none
  match altsStx with
  | `(invariantAlts| invariants? $_*) =>
    logWarningAt altsStx[0] "Invariant suggestions have not been ported from `mvcgen` and the \
      feature is slated for removal. If you found the old feature useful, send Sebastian Graf a \
      message."
  | _ => pure ()
  let stx' : TSyntax ``invariantAlts := ⟨altsStx⟩
  match stx' with
  | `(invariantAlts| $_invariantsKW $alts*) =>
    if alts.isEmpty then return some {}
    let mut map : Std.HashMap Nat Syntax := {}
    let mut dotOrCase := LBool.undef
    for h : i in 0...alts.size do
      let alt := alts[i]
      match alt with
      | `(invariantDotAlt| · $_rhs) =>
        if dotOrCase matches .false then
          throwErrorAt alt "Alternation between labelled and bulleted invariants is not supported."
        dotOrCase := .true
        map := map.insert (i + 1) alt
      | `(invariantCaseAlt| | $tag $_args* => $_rhs) =>
        if dotOrCase matches .true then
          throwErrorAt alt "Alternation between labelled and bulleted invariants is not supported."
        dotOrCase := .false
        let n? : Option Nat := do
          let `(binderIdent| $tag:ident) := tag | some (i + 1) -- positional fallback
          let .str .anonymous s := tag.getId | none
          s.dropPrefix? "inv" >>= String.Slice.toNat?
        let some n := n? | throwErrorAt tag s!"Could not parse invariant label; expected `inv<n>`."
        if map.contains n then
          throwErrorAt tag s!"Duplicate invariant alternative for `inv{n}`."
        map := map.insert n alt
      | _ => throwErrorAt alt "Expected `invariantDotAlt` or `invariantCaseAlt`."
    return some map
  | _ => return none

def isMonadicWP (m : Expr) : MetaM Bool := withDefault do
  try return (← synthInstanceOpt? ``Std.WP.MonadicWP #[some m]).isSome
  catch _ => return false

/-- The program type of a `distill` goal, the expected type of the `until` pattern. Peels leading
binders, then reads the concrete program type from a bare `wrp …` target, a `Refinement` or a
`pre ⊑ wrp …` entailment.
When the program type is `m α` with `m` a `MonadicWP` monad, the monad `m` is returned, otherwise
the whole program type. `none` when the goal exposes no program. -/
def inferProgType? (goalType : Expr) : MetaM (Option Expr) := withReducible do
  forallTelescopeReducing goalType fun _ body => do
    let body := body.consumeMData
    let progTy? : Option Expr ←
      if let some info := isWRPApp? body then
        pure (some info.Prog)
      else if body.isAppOfArity ``Distillery.Refinement 23 then
        pure (some (← inferType body.getAppArgs[13]!))
      else if let some (_, _, _, rhs) := body.app4? ``Lean.Order.PartialOrder.rel then
        pure ((isWRPApp? rhs).map (·.Prog))
      else
        pure none
    let some progTy := progTy? | return none
    let progTy ← whnf progTy
    if progTy.isApp then
      if ← isMonadicWP progTy.appFn! then
        return some progTy.appFn!
    return some progTy

def mkUntilPattern (xs : Array Expr) (e : Expr) : MetaM Sym.Pattern := do
  let pattern := e.abstract xs
  let mut varTypes := #[]
  for h : i in [0:xs.size] do
    varTypes := varTypes.push ((← inferType xs[i]).abstractRange i xs)
  let mut fnInfos : AssocList Name Sym.ProofInstInfo := {}
  for declName in pattern.getUsedConstants do
    if let some info ← Sym.mkProofInstInfo? declName then
      fnInfos := fnInfos.insertNew declName info
  let varInfos? ← Sym.mkProofInstArgInfo? xs
  return { levelParams := [], varTypes, pattern, fnInfos, varInfos?, checkTypeMask? := none }

def withPatternElab (k : TermElabM α) : TermElabM α :=
  Term.withoutModifyingElabMetaStateWithInfo <|
  withTheReader Term.Context ({ · with ignoreTCFailures := true }) <|
  Term.withoutErrToSorry k

def elabProgPattern (progTy : Expr) (p : Term) : TermElabM (Array Expr × Sym.Pattern) := do
  let expectedTy ← if (← inferType progTy).isArrow
    then pure (mkApp progTy (← mkFreshTypeMVar)) else pure progTy
  let e ← instantiateMVars (← Term.elabTerm p (some expectedTy))
  let xs := (e.collectMVars {}).result.map Expr.mvar
  return (xs, ← mkUntilPattern xs e)

def elabUntilPattern (progTy : Expr) (p : Term) : TermElabM Sym.Pattern :=
  withPatternElab <| withRef p do
    return (← elabProgPattern progTy p).2

structure ParsedArgs where
  config : Do.VCGen.Config
  ctx : Lean.Elab.Tactic.VCGen.Context
  scope : Scope
  coreScope : Scope
  invariantAlts? : Option (Std.HashMap Nat Syntax)

def parseArgs (stx : Syntax) (goal : MVarId) : TermElabM ParsedArgs := goal.withContext do
  let config ← runTacticM <| Do.elabConfig stx[1]
  warnIgnoredConfig config
  let (scope, coreScope) ← mkContext stx[2] goal
  let untilPat? ← if stx[3].isNone then pure none else
    let some progTy ← inferProgType? (← instantiateMVars (← goal.getType)).headBeta
      | throwError "distill: could not determine the program type of the goal"
    some <$> elabUntilPattern progTy ⟨stx[3][1]⟩
  let invariantAlts? ← parseInvariantMap stx[4]
  let simpArgs := if stx[5].isNone then #[] else stx[5][2].getSepArgs
  let simpMethods ← if config.simp then
      let thms ← elabSimpTheorems simpArgs
      pure (some { pre := Sym.Simp.beta >> Sym.Simp.reduceProj >> Sym.Simp.reduceControl
                   post := Sym.Simp.evalGround { maxExponent := distill.maxExponent.get (← getOptions) } >>
                     thms.rewrite Sym.Simp.dischargeSimpSelf })
    else if simpArgs.isEmpty then
      pure none
    else
      throwErrorAt stx[5] "`distill simp [...]` conflicts with the config option `simp := false`"
  let ctx : Lean.Elab.Tactic.VCGen.Context :=
    { backwardRules := ← mkBackwardRules, rintros := ← getDistillRIntros, simpMethods,
      simpConfig := { maxSteps := config.simpMaxSteps, maxDischargeDepth := config.simpMaxDischargeDepth },
      useJP := config.jp,
      errorOnMissingSpec := config.errorOnMissingSpec,
      debug := config.debug,
      internalize := config.internalize,
      invariantAlts := invariantAlts?.getD {},
      -- The `invariants` alternatives take no part in incremental elaboration.
      termCtx := { ← readThe Term.Context with tacSnap? := none },
      levelNames := ← Term.getLevelNames,
      untilPat? }
  return { config, ctx, scope, coreScope, invariantAlts? }

@[grind_tactic Grind.distillTac]
def evalSymDistill : Lean.Elab.Tactic.Grind.GrindTactic := fun stx =>
  Lean.Elab.Tactic.Grind.withTacticInfoContext stx[0] do
  let goal ← Lean.Elab.Tactic.Grind.getMainGoal
  let hole? ← unsealAbstractHole goal.mvarId
  let holeDecl? ← hole?.mapM (·.getDecl)
  let args ← parseArgs stx goal.mvarId
  let result ← Lean.Elab.Tactic.Grind.liftGrindM do
    if let some decl := holeDecl? then
      pureEnvExt.modifyState fun envs =>
        { envs with base.outer := decl.lctx.foldl (fun xs d => xs.insert d.fvarId) {} }
    run goal args.ctx args.scope args.coreScope args.config.stepLimit
  for (n, alt) in args.ctx.invariantAlts do
    if n > result.invariants.size then
      logWarningAt alt s!"Invariant alternative `inv{n}` does not match any invariant goal."
  let invariants ← result.invariants.filterM (not <$> ·.isAssigned)
  let newGoals ← Lean.Elab.Tactic.Grind.liftGrindM do
    let invGoals ← invariants.toList.mapM Grind.mkGoalCore
    return invGoals ++ result.vcs.toList
  Lean.Elab.Tactic.Grind.replaceMainGoal newGoals

def elabDistillDischarge (w? : Option (TSyntax `vcgenDischarge)) :
    TacticM (Option (TSyntax `grind)) :=
  match w? with
  | none   => return none
  | some w =>
    if w.raw.getKind == ``Lean.Parser.Tactic.vcgenDischargeGrind then
      return some ⟨w.raw[0]⟩
    else
      throwErrorAt w
        m!"`distill … with` expects a `grind`-mode discharging step, not a general tactic"
          ++ MessageData.hint' m!"Examples: `distill … with finish`, `distill … with intro`."

@[tactic distillTac]
def elabDistill : Tactic := fun stx => withMainContext do
  let `(tactic| distill%$tk $cfg:optConfig $[[$lems,*]]? $[until $u:term]? $(invs)?
        $[simp [$simpArgs,*]]? $[with $w:vcgenDischarge]?) := stx
    | throwUnsupportedSyntax
  let g? ← elabDistillDischarge w
  let cfg ← match g? with
    | some _ => pure cfg
    | none   => do
        let off ← `(optConfig| -internalize)
        pure (Lean.Parser.Tactic.appendConfig off cfg)
  let core ← `(grind| distill%$tk $cfg:optConfig $[[$lems,*]]? $[until $u:term]? $(invs)?
        $[simp [$simpArgs,*]]?)
  let step ← match g? with
    | some g => `(grind| $core <;> $g)
    | none   => pure core
  let goal ← getMainGoal
  let hole? ← unsealAbstractHole goal
  let holeDecl? ← hole?.mapM (·.getDecl)
  let params ← Grind.mkDefaultParams { clean := false }
  let (_, state) ← Grind.GrindTacticM.runAtGoal goal params (sym := true) do
    unless (← Grind.getUnsolvedGoals).isEmpty do
      Grind.evalGrindTactic step
  if let (some hole, some decl) := (hole?, holeDecl?) then
    checkHoleScope hole decl
    closeTables hole
  replaceMainGoal (state.goals.map (·.mvarId))

end Distillery.Tactic.Distill
