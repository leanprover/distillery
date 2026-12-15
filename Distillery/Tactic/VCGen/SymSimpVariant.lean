import Lean.Elab.Tactic.Grind.SimprocDSL
import Lean.Elab.Tactic.Grind.SimprocDSLBuiltin
import Lean.Meta.Sym.Simp.Variant
import Lean.Meta.Tactic.Grind.NormSymProcs

/-!
# `Sym.simp` variants for `sym_simp_def`

`sym_simp_def` simplifies with a `Sym.simp` variant that `register_sym_simp` declares. This module
adds the simprocs `beta`, `proj`, `matcher`, `reduce_control` and `ctor_eq` and the discharger
`self_or_grind` to the language of these variants. For example, a variant that unfolds the
definition `f` and closes the side conditions of its rules by `Sym.simp` or `grind` reads

```
register_sym_simp unfoldF where
  pre  := beta >> proj >> matcher >> reduce_control
  post := ground >> ctor_eq >> rewrite [f] with self_or_grind
```

* `beta` reduces a beta-redex, `proj` a projection of a constructor, and `matcher` a match on
  constructors.
* `reduce_control` decides the conditions of `ite`, `dite`, `cond` and `match`, and visits the
  branches of a condition that it cannot decide.
* `ctor_eq` reduces an equation between two constructor applications.
* `self_or_grind` closes a side condition by `Sym.simp`, and else by `grind`.
-/

open Lean Meta Elab

namespace Lean.Elab.Tactic.VCGen.Distill

/-- Beta-reduces the head of a term. -/
syntax (name := symSimprocBeta) "beta" : sym_simproc
/-- Reduces a projection of a constructor application. -/
syntax (name := symSimprocProj) "proj" : sym_simproc
/-- Reduces a `match` on constructors. -/
syntax (name := symSimprocMatcher) "matcher" : sym_simproc
/-- Decides the condition of `ite`, `dite`, `cond` and `match`, and visits the branches when the
condition stays open. -/
syntax (name := symSimprocReduceControl) "reduce_control" : sym_simproc
/-- Reduces an equation between two constructor applications. -/
syntax (name := symSimprocCtorEq) "ctor_eq" : sym_simproc
/-- Discharges a side condition by `Sym.simp`, and else by `grind`. -/
syntax (name := symDischSelfOrGrind) "self_or_grind" : sym_discharger

@[sym_simproc symSimprocBeta]
def elabSimprocBeta : Grind.SymSimprocElab := fun _ => return Sym.Simp.beta

@[sym_simproc symSimprocProj]
def elabSimprocProj : Grind.SymSimprocElab := fun _ => return Sym.Simp.reduceProj

@[sym_simproc symSimprocMatcher]
def elabSimprocMatcher : Grind.SymSimprocElab := fun _ => return Sym.Simp.reduceMatcher

@[sym_simproc symSimprocReduceControl]
def elabSimprocReduceControl : Grind.SymSimprocElab := fun _ => return Sym.Simp.reduceControl

@[sym_simproc symSimprocCtorEq]
def elabSimprocCtorEq : Grind.SymSimprocElab := fun _ => return Grind.NormSym.reduceCtorEq

/-- Discharge a side condition by `Sym.simp`, and else by `grind`. -/
def dischargeSimpSelfOrGrind (params : Grind.Params) : Sym.Simp.Discharger := fun e => do
  match ← Sym.Simp.dischargeSimpSelf e with
  | r@(.solved ..) => return r
  | _ =>
    let g ← mkFreshExprMVar e
    let r ← Grind.main g.mvarId! params
    if r.failure?.isNone then return .solved (← instantiateMVars g) true
    return .failed true

@[sym_discharger symDischSelfOrGrind]
def elabDischSelfOrGrind : Grind.SymDischargerElab := fun _ => do
  return dischargeSimpSelfOrGrind (← Grind.mkDefaultParams {})

/-- Run `k` in a `GrindTacticM` context without goals. -/
def runGrindTacticM (k : Grind.GrindTacticM α) : TermElabM α := do
  let params ← Grind.mkDefaultParams {}
  let (ctx, state) ← Grind.GrindM.run (params := params) do
    let ctx := {
      elaborator := `symSimpDef, ctx := ← readThe Meta.Grind.Context,
      sctx := ← readThe Sym.Context, methods := ← Grind.getMethods, params }
    return (ctx, { grindState := ← get, symState := ← getThe Sym.State, goals := [] })
  return (← Grind.GrindTacticM.run k ctx state).1

/-- The methods and the configuration of the `Sym.simp` variant `variant`, with the theorems of
the declarations `extras` after its `post` simprocs. The anonymous name stands for the default
variant: `control` and `arrow_telescope` before, `ground` and the `@[sym_simp]` set after visiting
the subterms of a term. The discharger of the variant closes the side conditions of `extras`, and
`self_or_grind` does so for the default variant. -/
def symSimpVariant (variant : Name) (extras : Array Name) :
    TermElabM (Sym.Simp.Methods × Sym.Simp.Config) := runGrindTacticM do
  let mut thms : Sym.Simp.Theorems := {}
  for n in extras do
    for thm in ← Sym.Simp.mkTheoremsFromDecl n do
      thms := thms.insert thm
  if variant.isAnonymous then
    let d := dischargeSimpSelfOrGrind (← Grind.mkDefaultParams {})
    let symSimp ← Sym.Simp.getSymSimpTheorems
    return ({ pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
              post := Sym.Simp.evalGround >> symSimp.rewrite d >> thms.rewrite d }, {})
  let some v := Sym.Simp.getSymSimpVariant? (← getEnv) variant
    | throwError "unknown Sym.simp variant `{variant}`"
  let elabOpt (stx? : Option Syntax) : Grind.GrindTacticM Sym.Simp.Simproc :=
    match stx? with
    | some stx => Grind.elabSymSimproc stx
    | none => return fun _ => return .rfl
  let d ← match v.discharger? with
    | some stx => Grind.elabSymDischarger stx
    | none => pure Sym.Simp.dischargeNone
  return ({ pre := ← elabOpt v.pre?, post := (← elabOpt v.post?) >> thms.rewrite d }, v.config)

/-- Simplify `c` with the `Sym.simp` variant `variant` and the theorems `extras`, as
`symSimpVariant`. Returns the normal form of `c` and the proof that `c` equals it. -/
def symSimpWithVariant (c : Expr) (variant : Name) (extras : Array Name) :
    TermElabM (Expr × Expr) := do
  let (methods, config) ← symSimpVariant variant extras
  Sym.SymM.run do
    let c ← Sym.shareCommon c
    let (r, _) ← Sym.Simp.SimpM.run (Sym.Simp.simp c) methods config
    match r with
    | .rfl .. => return (c, ← mkEqRefl c)
    | .step e h .. => return (e, h)

end Lean.Elab.Tactic.VCGen.Distill
