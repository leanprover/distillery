/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Elab/Tactic/VCGen/Frontend.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Sebastian Graf, Vladimir Gladshtein
-/

import Distillery.Tactic.Distill.Shim
import Lean.Elab.Tactic.VCGen.Frontend
import Lean.Elab.Tactic.Do.VCGen
import Lean.Elab.Tactic.VCGen.Context
import Lean.Elab.Tactic.VCGen.Driver
import Distillery.Tactic.Distill.Driver
import Lean.Elab.Tactic.VCGen.SimpAttr
import Distillery.Tactic.Distill.SetsInit
import Lean.Meta.Sym.Simp.EvalGround
import Lean.Meta.Sym.Simp.Reduce
import Lean.Meta.Sym.Simp.ControlFlow
import Lean.Meta.Sym.Simp.Rewrite
import Lean.Meta.Sym.Simp.Simproc
import Lean.Elab.Tactic.Grind.Main
import Lean.Elab.Tactic.Grind.Basic
import Lean.Meta.Sym.ProofInstInfo

/-!
# The `distill` tactic

`distill` proves a goal `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`. If `a` is a metavariable, `distill` synthesizes it.
`distill` applies the `@[distill]` specs to `wrp` goals and the `@[spec]` specs to `wp` goals.

`distill` takes the arguments of `vcgen`, except `frames`:

* `[...]`: a `Refinement` spec or a `pre ⊑ wrp …` spec applies to `wrp` goals. A `Triple` spec or a
  `pre ⊑ wp …` spec applies to `wp` goals. A definition `f` unfolds. An equation `l = r` rewrites
  the program `l` to `r`. `-foo` erases the spec `foo`, and `*` adds every local hypothesis.
* `until p`: the run stops at the first goal whose concrete program matches `p`.
* `invariants`, `simp [...]` and the configuration: as for `vcgen`.
* `with g`: `distill … with g` runs `distill … <;> g`.

`distill` is also a step of `sym => …` blocks.
-/

open Lean Parser Meta Elab Tactic Sym
open Lean.Elab.Tactic.Do Lean.Elab.Tactic.VCGen.SpecAttr

register_option distill.maxExponent : Nat := {
  defValue := 16
  descr := "the largest exponent `n` for which the `simp` step of `distill` evaluates a power `a ^ n` \
    of literals"
}

namespace Distillery.Tactic.Distill

open Lean.Elab.Tactic.VCGen

syntax (name := distillTac) "distill" optConfig
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  (&" until " term)?
  (invariantAlts)?
  (colGt &" simp" " [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "]")?
  (&" with " vcgenDischarge)? : tactic

namespace Grind

/-- `distill` step for `sym => …` blocks. No `with` clause: compose with subsequent grind
steps using `<;>` instead. -/
syntax (name := distillTac) "distill" optConfig
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  (&" until " term)?
  (invariantAlts)?
  (colGt &" simp" " [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "]")?
  : grind

end Grind

/-- A local helper for running config elaborators in TermElabM. -/
def runTacticM (x : TacticM α) (goals : List MVarId := [])  : TermElabM α :=
  x.run { elaborator := `distill } |>.run' { goals }


/--
Elaborate a term `t` of a `[...]` argument list once, as `simp` does: the result is the proof `t`
with its metavariables abstracted, and the level parameters that the abstraction introduces. `none`
when `t` elaborates to a `sorry`.
-/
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

/--
Parse the optional `[...]` argument list for `vcgen`, partitioning entries into
spec theorems and simp lemmas. Follows the same approach as
`Lean.Elab.Tactic.Do.VCGen.mkContext`: each entry is first tried as a spec theorem,
and on failure falls back to a simp/unfold lemma processed via `mkSimpContext`.
-/
def mkContext (lemmas : Syntax) (goal : MVarId) (ignoreStarArg := false) :
    TermElabM (Lean.Elab.Tactic.VCGen.Context × Scope) := do
  let mut specThms ← getDistillSpecTheorems
  let mut coreSpecThms ← getSpecTheorems
  let mut simpStuff := #[]
  let mut simpTermThms : Array SimpTheorem := #[]
  let mut starArg := false
  for arg in lemmas[1].getSepArgs do
    if arg.getKind == ``simpErase then
      -- Try to interpret as a spec theorem erasure; fall back to simp erasure. A definition
      -- registered with `attribute [spec] foo` contributes its unfold equations to the database, so
      -- `[-foo]` must erase each of those proofs, not just a proof named `foo`.
      let mut erased := false
      try
        if let some fvar ← Term.isLocalIdent? arg[1] then
          if let some specThm ← mkSpecTheoremFromLocal fvar.fvarId! then
            specThms := specThms.erase specThm.proof
            erased := true
          else if let some specThm ← VCGen.SpecAttr.mkSpecTheoremFromLocal fvar.fvarId! then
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
        simpStuff := simpStuff.push ⟨arg⟩ -- simp tracks its own erase stuff
    else if arg.getKind == ``simpLemma then
      unless arg[0].isNone && arg[1].isNone do
        -- When there is ←, →, ↑ or ↓ then this is for simp
        simpStuff := simpStuff.push ⟨arg⟩
        continue
      let term := arg[2]
      -- Deprecated constants are reported below if they are used as a spec, and by `simp` otherwise.
      match ← Term.withoutCheckDeprecated (Term.resolveId? term (withInfo := true)) <|>
          Term.elabCDotFunctionAlias? ⟨term⟩ with
      | some (.const declName _) =>
        try
          if let some thm ← mkSpecTheoremFromConst declName explicitSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← VCGen.SpecAttr.mkSpecTheoremFromConst declName explicitSpecPrio then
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
          else if let some thm ← VCGen.SpecAttr.mkSpecTheoremFromLocal fvar explicitSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
          else
            throwError "not a spec theorem"
        catch _ =>
          simpStuff := simpStuff.push ⟨arg⟩
      | _ =>
        -- A term that is not a bare identifier (e.g. `show l = r from h`, `foo x`, `@foo`).
        -- Mirror `simp`: elaborate once, register a spec proof as a spec, and any other proof as a
        -- simp lemma (which `addSimpSpecs` turns into an equational spec).
        if let some (levelParams, proof) ← elabProofArg term then
          if let some thm ← mkSpecTheoremFromStx term proof explicitSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← VCGen.SpecAttr.mkSpecTheoremFromStx term proof explicitSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
          else
            let thms ← mkSimpTheoremFromExpr (.stx (← mkFreshId) arg) levelParams proof
            simpTermThms := simpTermThms ++ thms
    else if arg.getKind == ``simpStar then
      starArg := true
      simpStuff := simpStuff.push ⟨arg⟩
    else
      throwUnsupportedSyntax
  -- Build a simp context from the collected per-call simp/unfold arguments only. Global
  -- `@[spec]`-registered equations and unfold definitions already live in the internal spec
  -- database (inserted at annotation time), so the context is not seeded from `mvcgen_simp`.
  let stx ← `(tactic| simp +unfoldPartialApp -zeta [$(Syntax.TSepArray.ofElems simpStuff),*])
  let res ← runTacticM (goals := [goal]) <| mkSimpContext stx.raw
    (eraseLocal := false)
    (simpTheorems := pure {})
    (ignoreStarArg := ignoreStarArg)
  let mut simpThms := res.ctx.simpTheorems[0]?.getD {}
  for thm in simpTermThms do
    simpThms := simpThms.addSimpTheorem thm
  -- Add local spec hypotheses when `*` is used.
  if starArg && !ignoreStarArg then
    let fvars ← getPropHyps
    for fvar in fvars do
      unless specThms.isErased (.local fvar) || coreSpecThms.isErased (.local fvar) do
        try
          if let some thm ← mkSpecTheoremFromLocal fvar starSpecPrio then
            specThms := specThms.insert thm
          else if let some thm ← VCGen.SpecAttr.mkSpecTheoremFromLocal fvar starSpecPrio then
            coreSpecThms := coreSpecThms.insert thm
        catch _ => continue
  let backwardRules ← mkBackwardRules
  let allSpecThms ← addSimpSpecs specThms simpThms
  let ctx : Lean.Elab.Tactic.VCGen.Context := { backwardRules, rintros := ← getDistillRIntros }
  return (ctx, { specs := allSpecThms, core := { specs := ← addSimpSpecs coreSpecThms simpThms } })

/-- True iff `m` carries a `MonadicWP m _ _` instance, i.e. it is a genuine weakest-precondition monad
rather than a deep-embedding program type with a bespoke `WP`. The `Pred`/`EPosts` `outParam`s are left
as metavariables for instance search to fill; instance search runs at default transparency, while the
caller reduces types at reducible transparency. -/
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
      else if let some (_, _, _, rhs) := body.app4? ``Lean.Order.PartialOrder.rel then
        pure ((isWRPApp? rhs).map (·.Prog))
      else if body.isAppOfArity ``Distillery.Refinement 23 then
        pure (some (← inferType body.getAppArgs[13]!))
      else
        pure none
    let some progTy := progTy? | return none
    let progTy ← whnf progTy
    if progTy.isApp then
      if ← isMonadicWP progTy.appFn! then
        return some progTy.appFn!
    return some progTy


/-- Warn about `vcgen` config options that are accepted by the parser but currently
ignored at runtime. As more options gain implementation support, drop their checks
here. Options with implemented semantics (`elimLets`, `stepLimit`, `invariants?`) are silently
accepted. -/
def warnIgnoredConfig (config : Do.VCGen.Config) : MetaM Unit := do
  let default : Do.VCGen.Config := {}
  if config.leave != default.leave then
    logWarning "distill: the `leave` config option is currently ignored."
  if config.trivial != default.trivial then
    logWarning "distill: the `trivial` config option is currently ignored."

/--
The theorems of `vcgen`'s simp set: the `@[vcgen_simp]` theorems and the arguments `args` of the
`simp [...]` clause. An argument is a theorem or definition name, a local hypothesis, a proof term,
or `*` for every local hypothesis that is a proposition.
-/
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

/--
Pre-parse the optional `invariantAlts` syntax into a map from invariant number
to alt syntax. Bullet form `· $rhs` is positional (1-based: bullet at index `i`
maps to key `i+1`); labelled form `| inv<n> $args* => $rhs` is keyed by the
parsed `n`, so out-of-order labels are supported.

The `invariants?` form warns that suggestions are not available in `vcgen` and parses its
alternatives like `invariants`. Returns `none` when no `invariants` clause is provided. Errors on
mixed bullet/labelled forms (one or the other is enforced by the `dotOrCase` flag in the upstream
elaborator; we replicate that check here).
-/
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

/-- Parsed `vcgen` arguments shared by the two entry points. -/
structure ParsedArgs where
  config : Do.VCGen.Config
  ctx : Lean.Elab.Tactic.VCGen.Context
  scope : Scope
  invariantAlts? : Option (Std.HashMap Nat Syntax)

/-- Build a `Sym.Pattern` from `e` by abstracting the metavariables `xs` into pattern variables.
`checkTypeMask?` is `none` because `until` holes appear as function arguments, whose types the
enclosing application already constrains. -/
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

/-- Run a program-pattern elaboration in the goal context: ignore type-class failures, disable `sorry`
elaboration, and restore the meta state afterwards while keeping info trees so hovers work on the
pattern. -/
def withPatternElab (k : TermElabM α) : TermElabM α :=
  Term.withoutModifyingElabMetaStateWithInfo <|
  withTheReader Term.Context ({ · with ignoreTCFailures := true }) <|
  Term.withoutErrToSorry k

/-- Elaborate a program pattern term `p` against the program monad `m` (expected type `m _`, so
overloaded heads resolve), returning its pattern variables (the collected metavariables: holes and
synthetic holes) and the resulting `Sym.Pattern`. -/
def elabProgPattern (progTy : Expr) (p : Term) : TermElabM (Array Expr × Sym.Pattern) := do
  -- A monad `m : Type → Type` expects the program at `m _` so its overloaded head resolves; a
  -- deep-embedding program type is already saturated and is used directly.
  let expectedTy ← if (← inferType progTy).isArrow
    then pure (mkApp progTy (← mkFreshTypeMVar)) else pure progTy
  let e ← instantiateMVars (← Term.elabTerm p (some expectedTy))
  let xs := (e.collectMVars {}).result.map Expr.mvar
  return (xs, ← mkUntilPattern xs e)

/-- Build an `until` pattern (holes `_` allowed, as in `conv in $t`) against the goal program type
`progTy` as expected type, so overloaded heads resolve. The holes become pattern variables. -/
def elabUntilPattern (progTy : Expr) (p : Term) : TermElabM Sym.Pattern :=
  withPatternElab <| withRef p do
    return (← elabProgPattern progTy p).2

/-- Parse `vcgen` arguments. -/
def parseArgs (stx : Syntax) (goal : MVarId) : TermElabM ParsedArgs := goal.withContext do
  let config ← runTacticM <| elabConfig stx[1]
  warnIgnoredConfig config
  -- `elimLets` defaults to `false` in `vcgen` (vs. `true` in upstream `mvcgen`):
  -- existing tests rely on let-bindings being preserved in VC local contexts so that
  -- `case vcN bs* =>` patterns line up. Re-enabling on opt-in would require detecting
  -- explicit `(elimLets := true)` at the syntax level (upstream `Config` can't
  -- distinguish "default true" from "user-set true"); not yet wired.
  let (ctx, scope) ← mkContext stx[2] goal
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
  let ctx := { ctx with
    simpMethods,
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
  return { config, ctx, scope, invariantAlts? }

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

/-- `vcgen` step inside `sym => …` blocks. -/
@[grind_tactic Grind.distillTac]
def evalSymDistill : Lean.Elab.Tactic.Grind.GrindTactic := fun stx =>
  -- The `vcgen` keyword shows the goal before and the goals after VC generation, so the goals after
  -- remain visible when a `with` clause discharges them.
  Lean.Elab.Tactic.Grind.withTacticInfoContext stx[0] do
  let goal ← Lean.Elab.Tactic.Grind.getMainGoal
  let hole? ← unsealAbstractHole goal.mvarId
  let holeDecl? ← hole?.mapM (·.getDecl)
  let args ← parseArgs stx goal.mvarId
  let result ← Profile.withProfile <| Lean.Elab.Tactic.Grind.liftGrindM do
    let scope := match holeDecl? with
      | some decl => { args.scope with pureEnv.outer := decl.lctx.foldl (·.insert ·.fvarId) {} }
      | none => args.scope
    run goal args.ctx scope args.config.stepLimit
  for (n, alt) in args.ctx.invariantAlts do
    if n > result.invariants.size then
      logWarningAt alt s!"Invariant alternative `inv{n}` does not match any invariant goal."
  let invariants ← result.invariants.filterM (not <$> ·.isAssigned)
  let newGoals ← Lean.Elab.Tactic.Grind.liftGrindM do
    let invGoals ← invariants.toList.mapM Grind.mkGoalCore
    return invGoals ++ result.vcs.toList
  Lean.Elab.Tactic.Grind.replaceMainGoal newGoals

/-- Validate the optional `with` clause of `vcgen`. It must be a `grind`-mode step so it can share
`vcgen`'s internalised E-graph; the `vcgenDischarge` category's `tactic` alternative is a catch-all
that exists only so a non-`grind` step is reported here with a helpful error rather than a raw
`expected grind` parser error. -/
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

/-- Tactic-level `vcgen`. Reuses the grind-mode implementation by re-quoting the
input as `Grind.vcgen …` and running it inside a `GrindTacticM` context built
without `withProtectedMCtx`, so leftover `Grind.Goal`s flow back as the new tactic
goals. The optional `with $g:grind` clause runs as `<;> $g` and lets the user-supplied
grind step share an internalised E-graph with `vcgen`. -/
@[tactic distillTac]
def elabDistill : Tactic := fun stx => withMainContext do
  let `(tactic| distill%$tk $cfg:optConfig $[[$lems,*]]? $[until $u:term]? $(invs)?
        $[simp [$simpArgs,*]]? $[with $w:vcgenDischarge]?) := stx
    | throwUnsupportedSyntax
  let g? ← elabDistillDischarge w
  -- Without `with`, no downstream grind step will read the E-graph, so opt out of
  -- internalisation; `with` keeps the default `internalize := true`.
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
  -- `clean := false` keeps inaccessible binder names (no `exposeNames`), so users can
  -- still rename them with `case vcN h => …`.
  let params ← Grind.mkDefaultParams { clean := false }
  let (_, state) ← Grind.GrindTacticM.runAtGoal goal params (sym := true) do
    unless (← Grind.getUnsolvedGoals).isEmpty do
      Grind.evalGrindTactic step
  if let (some hole, some decl) := (hole?, holeDecl?) then
    checkHoleScope hole decl
    closeTables hole
  replaceMainGoal (state.goals.map (·.mvarId))

end Distillery.Tactic.Distill
