/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified from `Lean/Meta/Sym/Pattern.lean`, `Lean/Meta/Sym/Apply.lean` and
`Lean/Elab/Tactic/VCGen/Util.lean` of the Lean toolchain. See `patches/vcgen/`.
Authors: Leonardo de Moura
-/
module
public import Lean.Meta.Sym.Pattern
public import Lean.Meta.Sym.Apply
public import Lean.Elab.Tactic.VCGen.Util
public import Lean.Meta.Sym.InferType
public import Lean.Meta.Sym.Offset
import Lean.Util.FindMVar
import Init.Data.Range.Polymorphic.Iterators
public import Lean.Meta.Tactic.Grind.Main
public import Lean.Elab.Tactic.VCGen.Context
public import Lean.Elab.Tactic.VCGen.Reduce
public import Lean.Meta.Sym.AlphaShareBuilder
public import Lean.Meta.Sym.InstantiateMVarsS
public import Lean.Meta.Sym.Intro
public import Lean.Meta.Sym.Simp.Goal
public import Lean.Meta.Sym.Simp.Telescope
public import Lean.Meta.Sym.Util
public import Lean.Meta.Sym.SymM
public import Lean.Data.AssocList
import Lean.Meta.SynthInstance
import Lean.Meta.Sym.InstantiateS
import Lean.Meta.Sym.AbstractS
import Lean.Meta.Sym.IsClass
import Lean.Meta.Sym.MaxFVar
import Lean.Meta.Sym.OccursCheck
import Lean.Meta.Sym.ProofInstInfo
import Lean.Meta.Sym.Eta
import Lean.Meta.HasAssignableMVar
import Init.Data.List.MapIdx
import Init.Data.Nat.Internal.Linear
import Std.Do.Triple.Basic
public import Distillery.Tactic.Distill.Profile

public section
namespace Distillery.Tactic.Distill.SymUnify
open Lean Meta Sym
open Lean.Meta.Sym.Internal

/-!
This module implements efficient pattern matching and unification module for the symbolic simulation
framework (`Sym`). The design prioritizes performance by using a two-phase approach:

# Phase 1 (Syntactic Matching)
- Patterns use de Bruijn indices for expression variables and renamed level params (`_uvar.0`, `_uvar.1`, ...) for universe variables
- Matching is purely structural after reducible definitions are unfolded during preprocessing
- Universe levels are eagerly normalized in patterns and normalized on the target side during matching
- `tryApproxMaxMax` handles `max` commutativity when one argument matches structurally. It is relevant
  for constraints such as `max ?u a =?= max a b`
- Binders and term metavariables are deferred to Phase 2

# Phase 2 (Pending Constraints)
- Handles binders (Miller patterns) and metavariable unification
- Converts remaining de Bruijn variables to metavariables
- Falls back to structural `isDefEqS` when necessary.
- It still uses the standard `isDefEq` for instances.

# Key design decisions:
- Preprocessing unfolds reducible definitions and performs beta/zeta reduction
- Kernel projections are expected to be folded as projection applications before matching
- Assignment conflicts are deferred to pending rather than invoking `isDefEq` inline
- `instantiateRevS` ensures maximal sharing of result expressions
-/

def uvarPrefix : Name := `_uvar

/-- Returns `true` if the `i`th argument / pattern variable is an instance. -/
def Pattern.isInstance (p : Pattern) (i : Nat) : Bool := Id.run do
  let some varInfos := p.varInfos? | return false
  varInfos.argsInfo[i]!.isInstance

def isUVar (n : Name) : Bool := Id.run do
  let .num p _ := n | return false
  return p == uvarPrefix

def isUVar? (n : Name) : Option Nat := Id.run do
  let .num p idx := n | return none
  unless p == uvarPrefix do return none
  return some idx

structure UnifyM.Context where
  pattern   : Pattern
  unify     : Bool := true
  zetaDelta : Bool := true
  /--
  `mvarCounter` at the start of the match/unify operation. Metavariables with
  `decl.index ≥ mvarCounterSaved` were created by this operation (for uncovered pattern
  variables and instances); metavariables with a smaller index occur in the target term
  and must be treated as opaque atoms when `unify := false`.
  -/
  mvarCounterSaved : Nat := 0

structure UnifyM.State where
  eAssignment  : Array (Option Expr)   := #[]
  uAssignment  : Array (Option Level)  := #[]
  ePending     : Array (Expr × Expr)   := #[]
  uPending     : Array (Level × Level) := #[]
  iPending     : Array (Expr × Expr)   := #[]
  /--
  Contains the index of the pattern variables that we must check whether its type
  matches the type of the value assigned to it.
  -/
  tPending     : Array Nat             := #[]
  /-- `max` level constraints delayed until the end of phase 1. See `processLevel`. -/
  uDelayed     : Array (Level × Level) := #[]
  us           : List Level            := []
  args         : Array Expr            := #[]
  /-- Accumulates the flag described at `MatchUnifyResult.assignedOld`. -/
  assignedOld  : Bool                  := false

abbrev UnifyM := ReaderT UnifyM.Context StateRefT UnifyM.State SymM

def pushPending (p : Expr) (e : Expr) : UnifyM Unit :=
  modify fun s => { s with ePending := s.ePending.push (p, e) }

def pushLevelPending (u : Level) (v : Level) : UnifyM Unit :=
  modify fun s => { s with uPending := s.uPending.push (u, v) }

def pushInstPending (p : Expr) (e : Expr) : UnifyM Unit :=
  modify fun s => { s with iPending := s.iPending.push (p, e) }

/--
Mark pattern variable `i` for type checking. That is, at the end of phase 1
we must check whether the type of this pattern variable is compatible with the type of
the value assigned to it.
-/
def pushCheckTypePending (i : Nat) : UnifyM Unit :=
  modify fun s => { s with tPending := s.tPending.push i }

def assignExprIfUnassigned (bidx : Nat) (e : Expr) : UnifyM Unit := do
  let s ← get
  let i := s.eAssignment.size - bidx - 1
  if s.eAssignment[i]!.isNone then
    modify fun s => { s with eAssignment := s.eAssignment.set! i (some e) }

def assignExpr (bidx : Nat) (e : Expr) : UnifyM Bool := do
  let s ← get
  let i := s.eAssignment.size - bidx - 1
  if let some e' := s.eAssignment[i]! then
    if isSameExpr e e' then return true
    else
      pushPending e' e
      return true
  else
    modify fun s => { s with eAssignment := s.eAssignment.set! i (some e) }
    if (← read).pattern.checkTypeMask?.isSome then
      pushCheckTypePending i
    return true

def assignLevel (uidx : Nat) (u : Level) : UnifyM Bool := do
  if let some u' := (← get).uAssignment[uidx]! then
    isLevelDefEq u u'
  else
    modify fun s => { s with uAssignment := s.uAssignment.set! uidx (some u) }
    return true

/-- Returns `true` is `u` has assigned uvars. -/
def hasAssignedUVars (assignment : Array (Option Level)) (u : Level) : Bool :=
  go u
where
  go (u : Level) : Bool := Id.run do
    unless u.hasParam do return false
    match u with
    | .succ u₁ => go u₁
    | .max u₁ u₂ | .imax u₁ u₂ => go u₁ || go u₂
    | .param name =>
      let some uidx := isUVar? name | return false
      if h : uidx < assignment.size then return assignment[uidx].isSome
      return false
    | _ => false

/-- Returns `true` if `u` has unassigned uvars. -/
def hasUnassignedUVars (assignment : Array (Option Level)) (u : Level) : Bool :=
  go u
where
  go (u : Level) : Bool := Id.run do
    unless u.hasParam do return false
    match u with
    | .succ u₁ => go u₁
    | .max u₁ u₂ | .imax u₁ u₂ => go u₁ || go u₂
    | .param name =>
      let some uidx := isUVar? name | return false
      if h : uidx < assignment.size then return assignment[uidx].isNone
      return false
    | _ => false

/-- Substitutes uvars in `u` with their assignments. -/
def substAssignedUVars (assignment : Array (Option Level)) (u : Level) : Level :=
  go u
where
  go (u : Level) : Level := Id.run do
    match u with
    | .succ u₁    => return .succ (go u₁)
    | .max u₁ u₂  => return .max (go u₁) (go u₂)
    | .imax u₁ u₂ => return .imax (go u₁) (go u₂)
    | .param name =>
      let some uidx := isUVar? name | return u
      if h : uidx < assignment.size then
        let some v := assignment[uidx] | return u
        return v
      else
        return u
    | _ => return u

/-- Substitutes uvars in `u` with their assignments, and then normalize. -/
def substAssignedUVarsAndNormalize (u : Level) : UnifyM Level := do
  let assignment := (← get).uAssignment
  unless hasAssignedUVars assignment u do return u
  let v := substAssignedUVars assignment u
  return v.normalize

/--
Returns true if `u` is `max v ?m` (or variant). That is, we solve `max v ?m =?= v` as `?m := v`.
This is an approximation. For example, we ignore the solution `?m := 0`.

**Note**: The same approximation is used at LevelDefEq.lean
-/
def tryApproxSelfMax (u v : Level) : UnifyM Bool := do
  match u with
  | .max (.param uName) v'
  | .max v' (.param uName) =>
    let some uidx := isUVar? uName | return false
    solve v' uidx
  | _ => return false
where
  solve (v' : Level) (uidx : Nat) : UnifyM Bool := do
    if v == v' then
      assignLevel uidx v
    else
      return false

/-- Similar to `Meta.decLevel?`, but never assigns metavariables. -/
partial def decLevel? : Level → Option Level
  | .zero | .mvar _ | .param _     => none
  | .succ u => some u
  | .max u v => processMax u v
  /- Remark: If `decLevel? v` returns `some ...`, then `imax u v` is equivalent to `max u v`. -/
  | .imax u v => processMax u v
where
  processMax (u v : Level) : Option Level := do
    let u ← decLevel? u
    let v ← decLevel? v
    return mkLevelMax' u v

def hasUVar (u : Level) : Bool :=
  match u with
  | .succ u₁    => hasUVar u₁
  | .max u₁ u₂ | .imax u₁ u₂ => hasUVar u₁ || hasUVar u₂
  | .param name => isUVar name
  | _ => false

/--
Returns `true` and add `u =?= v` to pending list IF
- `u` is of the form `max .. ..` or `imax .. ..`, and
- `u` contains `UVars`
-/
def tryPostponeMaxCnstr (u : Level) (v : Level) : UnifyM Bool := do
  match u with
  | .max u₁ u₂ | .imax u₁ u₂ =>
    if hasUVar u₁ || hasUVar u₂ then
      pushLevelPending u v
      return true
    return false
  | _ => return false

/-- Solves `u =?= v`. `v` must be normalized. -/
partial def processLevelCore (u : Level) (v : Level) : UnifyM Bool := do
  /-
  **Note**: If new uvars in `u` have been assigned, we continue replace them, and
  continue the search. The motivation for using `substAssignedUVarsAndNormalize` is
  `processLevels [_uvar.0, max _uvar.0 _uvar.1] [0, u_1]`
  which invokes `processLevel _uvar.0 0` and assigns `_uvar.0` before we invoke
  `processLevel (max _uvar.0 _uvar.1) u_1`
  -/
  let u ← substAssignedUVarsAndNormalize u
  go u v
where
  go (u : Level) (v : Level) : UnifyM Bool := do
    match u, v with
    | .zero, .zero => return true
    | .succ u, .succ v => go u v
    | .zero, .succ _ => return false
    | .succ _, .zero => return false
    | .zero, .max v₁ v₂ => go .zero v₁ <&&> go .zero v₂
    | .max u₁ u₂, .zero => go u₁ .zero <&&> go u₂ .zero
    | .zero, .imax _ v => go .zero v
    | .imax _ u, .zero => go u .zero
    | .max u₁ u₂, .max v₁ v₂ =>
      -- Decomposing guesses the values of unassigned uvars. We postpone the constraint until the
      -- types of the pattern variables have been checked at `mkPreResult`, which may assign them.
      if (← tryPostponeMaxCnstr u v) then
        return true
      -- tryApproxMaxMax: find a shared concrete arg between both sides
      if u₂ == v₁ then go u₁ v₂
      else if u₁ == v₂ then go u₂ v₁
      else go u₁ v₁ <&&> go u₂ v₂
    | .imax u₁ u₂, .imax v₁ v₂ => go u₁ v₁ <&&> go u₂ v₂
    | .param uName, _ =>
      if let some uidx := isUVar? uName then
        assignLevel uidx v
      else if u == v then
        return true
      else if v.isMVar && (← read).unify then
        pushLevelPending u v
        return true
      else
        return false
    | .mvar _, _ | _, .mvar _ =>
      if (← read).unify then
        pushLevelPending u v
        return true
      else
        return false
    | _, _ =>
      if (← tryApproxSelfMax u v) then
        return true
      if let .succ u := u then
        if let some v := decLevel? v then
          return (← go u v)
      if let .succ v := v then
        if let some u := decLevel? u then
          return (← go u v)
      if (← tryPostponeMaxCnstr u v) then
        return true
      return false

def processLevel (u : Level) (v : Level) : UnifyM Bool := do
  let v := v.normalize
  /-
  **Note**: A `max` constraint with unassigned uvars is underdetermined. For example,
  `max (_uvar.0+1) (_uvar.1+1) =?= max (max (u+1) (v+1)) (w+1)` is satisfied by `_uvar.0 := max u v`,
  but a later `Prod.{_uvar.0, _uvar.1} =?= Prod.{u, max v w}` requires `_uvar.0 := u`. Thus, we delay
  these constraints until the end of phase 1 (see `processDelayedLevels`).
  -/
  if u.isMax && v.isMax && hasUnassignedUVars (← get).uAssignment u then
    modify fun s => { s with uDelayed := s.uDelayed.push (u, v) }
    return true
  processLevelCore u v

def processLevels (us : List Level) (vs : List Level) : UnifyM Bool := do
  match us, vs with
  | [],    []    => return true
  | [],    _::_  => return false
  | _::_,  []    => return false
  | u::us, v::vs => processLevel u v <&&> processLevels us vs

/--
Solves the `max` constraints delayed by `processLevel`. A constraint whose uvars are still unassigned
is postponed to phase 2 (see `processLevelCore`).
-/
def processDelayedLevels : UnifyM Bool := do
  let uDelayed := (← get).uDelayed
  if uDelayed.isEmpty then return true
  for (u, v) in uDelayed do
    unless (← processLevelCore u v) do return false
  return true

/--
Returns `true` if `e` is an assigned metavariable.
-/
def isAssignedMVar (e : Expr) : MetaM Bool :=
  match e with
  | .mvar mvarId => mvarId.isAssigned
  | _            => return false

/--
Returns `true` if the mismatched constraint `p =?= e` should be postponed because it may
become solvable after other arguments assign the pattern variables in `p`. This is the case
when `p` is `t + k` with pattern variables in `k`, and `e` is a numeral or an offset.

Examples:
- `3 + (1 + #1) =?= 5`
- `#1 + #2 =?= 4`
- `(#1 + 1) + #2 =?= t + 3`
-/
def isQuasiOffsetCnstr (p : Expr) (e : Expr) : Bool :=
  match_expr p with
  | HAdd.hAdd _ _ _ _ _ k =>
    k.hasLooseBVars && ((isNatValue? e).isSome || (Sym.isOffset? e).isSome)
  | _ => false

/--
Zeta-reduces the `let` telescope `e` in one pass: `let x₁ := v₁; …; let xₙ := vₙ; b` becomes
`b[v₁, …, vₙ]`. It assumes `e` is maximally shared, and ensures the result is too.
-/
def instantiateLetsS (e : Expr) : SymM Expr := do
  goS e #[]
where
  goS (e : Expr) (subst : Array Expr) : SymM Expr := do
    match e with
    | .letE _ _ v b _ => goS b (subst.push (← instantiateRevBetaS v subst))
    | _ => instantiateRevBetaS e subst

/--
Like `instantiateLetsS`, but `e` does not need to be maximally shared. The result is maximally
shared if `e` is.
-/
def instantiateLets (e : Expr) : SymM Expr := do
  if (← isMaxShared e) then instantiateLetsS e else return go e #[]
where
  go (e : Expr) (subst : Array Expr) : Expr :=
    match e with
    | .letE _ _ v b _ => go b (subst.push (v.instantiateBetaRevRange 0 subst.size subst))
    | _ => e.instantiateBetaRevRange 0 subst.size subst

partial def process (p : Expr) (e : Expr) : UnifyM Bool := do
  -- A pattern subterm internalized into the same table as the target shares its pointer, so a
  -- pointer match is a closed term equal to the target with no variables left to bind.
  if isSameExpr p e then return true
  let e' := etaReduce e |>.consumeMData
  if !isSameExpr e e' then
    -- **Note**: We eagerly eta reduce patterns and consume mdata
    process p e'
  else match p with
  | .bvar bidx => assignExpr bidx e
  | .mdata _ p => process p e
  | .const declName us =>
    processConst declName us e <||> checkLet p e <||> checkLetVar p e <||> checkMVar p e
  | .sort u =>
    processSort u e <||> checkLet p e <||> checkLetVar p e <||> checkMVar p e
  | .app .. =>
    processApp p e <||> checkMVar p e
  | .forallE .. | .lam .. =>
    pushPending p e
    return true
  | .proj .. =>
    throwError "unexpected kernel projection term during unification/matching{indentExpr e}\npre-process and fold them as projection applications"
  | .fvar _ =>
    /-
    **Note**: Most patterns do not have free variables since they are created from
    top-level theorems. That said, some user may want to create patterns using local hypotheses, and they
    may contain free variables. This is not the common case. So, we just push to pending an continue.
    -/
    pushPending p e
    return true
  | .mvar _ | .lit _ =>
    pure (p == e) <||> checkLet p e <||> checkLetVar p e <||> checkMVar p e
  | .letE .. => unreachable!
where
  checkMVar (p : Expr) (e : Expr) : UnifyM Bool := do
    if (← isAssignedMVar e) then
      process p (← instantiateMVarsS e)
    else if (← read).unify && e.getAppFn.isMVar then
      pushPending p e
      return true
    else
      return false

  checkLet (p : Expr) (e : Expr) : UnifyM Bool := do
    let e := e.consumeMData
    unless e.isLet do return false
    process p (← instantiateLetsS e)

  checkLetVar (p : Expr) (e : Expr) : UnifyM Bool := do
    unless (← read).zetaDelta do return false
    let .fvar fvarId := e | return false
    let some value ← getLetValueS? fvarId | return false
    process p value

  processOffset (p : Offset) (e : Offset) : UnifyM Bool := do
   -- **Note** Recall that we don't assume patterns are maximally shared terms.
    match p, e with
    | .num _, .num _ => unreachable!
    | .num k₁, .add e k₂ =>
      if k₁ < k₂ then return false
      process (mkNatLit (k₁ - k₂)) e
    | .add p k₁, .num k₂ =>
      if k₂ < k₁ then return false
      process p (← share (mkNatLit (k₂ - k₁)))
    | .add p k₁, .add e k₂ =>
      if k₁ == k₂ then
        process p e
      else if k₁ < k₂ then
        if k₁ == 0 then return false
        process p (← share (mkNatAdd e (mkNatLit (k₂ - k₁))))
      else
        if k₂ == 0 then return false
        process (mkNatAdd p (mkNatLit (k₁ - k₂))) e

  processConstApp (declName : Name) (p : Expr) (e : Expr) : UnifyM Bool := do
    let some info := (← read).pattern.fnInfos.find? declName | process.processAppDefault p e
    let numArgs := p.getAppNumArgs
    processAppWithInfo p e (numArgs - 1) info

  processApp (p : Expr) (e : Expr) : UnifyM Bool := withIncRecDepth do
    let f := p.getAppFn
    let .const declName _ := f | processAppDefault p e
    if (← processConstApp declName p e) then
      return true
    else if let some p' := isOffset?' declName p then
      processOffset p' (toOffset e)
    else if isQuasiOffsetCnstr p e then
      -- Postpone: constraint may become an offset one after pattern variables are assigned.
      pushPending p e
      return true
    else if let some e' := Sym.isOffset? e then
      processOffset (toOffset p) e'
    else
      return false

  processAppWithInfo (p : Expr) (e : Expr) (i : Nat) (info : ProofInstInfo) : UnifyM Bool := do
    let .app fp ap := p | if e.isApp then return false else process p e
    let .app fe ae := e.consumeMData | checkLet p e <||> checkLetVar p e
    unless (← processAppWithInfo fp fe (i - 1) info) do return false
    if h : i < info.argsInfo.size then
      let argInfo := info.argsInfo[i]
      if argInfo.isInstance then
        if let .bvar bidx := ap then
          assignExprIfUnassigned bidx ae
        else
          pushInstPending ap ae
        return true
      else if argInfo.isProof then
        if let .bvar bidx := ap then
          assignExprIfUnassigned bidx ae
        return true
      else
        process ap ae
    else
      process ap ae

  processAppDefault (p : Expr) (e : Expr) : UnifyM Bool := do
    let .app fp ap := p | if e.isApp then return false else process p e
    let .app fe ae := e.consumeMData | checkLet p e <||> checkLetVar p e
    unless (← processAppDefault fp fe) do return false
    process ap ae

  processConst (declName : Name) (us : List Level) (e : Expr) : UnifyM Bool := do
    let .const declName' us' := e | return false
    unless declName == declName' do return false
    processLevels us us'

  processSort (u : Level) (e : Expr) : UnifyM Bool := do
    let .sort v := e | return false
    processLevel u v

/--
Attempts to assign a level metavariable `u` to value `v`.
Returns `true` if `u` is an assignable level metavariable and the assignment succeeds.
Returns `false` if `u` is not a metavariable, is not assignable, is already assigned, or occurs in `v`.
-/
def tryAssignLevelMVar (u : Level) (v : Level) : MetaM Bool := do
  let .mvar mvarId := u | return false
  unless (← isLevelMVarAssignable mvarId) do return false
  if (← isLevelMVarAssigned mvarId) then return false
  if v.hasMVar && u.occurs v then return false
  assignLevelMVar mvarId v
  return true

def substAssignedMVarsAndNormalize (u : Level) : MetaM Level := do
  unless (← hasAssignedLevelMVar u) do return u.normalize
  let u ← instantiateLevelMVars u
  return u.normalize

/--
Structural definitional equality for universe levels.
Uses `tryApproxMaxMax` to handle `max` commutativity when one argument matches structurally.
Attempts metavariable assignment in both directions if structural matching fails.
-/
partial def isLevelDefEqS (u : Level) (v : Level) : MetaM Bool := do
  let tryNormalizeFirst (k : MetaM Bool) : MetaM Bool := do
    /-
    If `u` and `v` have assigned metavariables or can be normalized, apply substitutions and normalize.
    Otherwise, execute `k`.
    -/
    let u' ← substAssignedMVarsAndNormalize u
    let v' ← substAssignedMVarsAndNormalize v
    if u' != u || v' != v then isLevelDefEqS u' v'
    else k
  if u == v then return true
  match u, v with
  | .param _, .param _ => return false
  | .zero, .zero => unreachable!
  | .succ u, .succ v => isLevelDefEqS u v
  | .zero, .succ _ => return false
  | .succ _, .zero => return false
  | .zero, .max v₁ v₂ => isLevelDefEqS .zero v₁ <&&> isLevelDefEqS .zero v₂
  | .max u₁ u₂, .zero => isLevelDefEqS u₁ .zero <&&> isLevelDefEqS u₂ .zero
  | .zero, .imax _ v => isLevelDefEqS .zero v
  | .imax _ u, .zero => isLevelDefEqS u .zero
  | .max u₁ u₂, .max v₁ v₂ =>
    if u₂ == v₁ then isLevelDefEqS u₁ v₂
    else if u₁ == v₂ then isLevelDefEqS u₂ v₁
    else tryNormalizeFirst (isLevelDefEqS u₁ v₁ <&&> isLevelDefEqS u₂ v₂)
  | .imax u₁ u₂, .imax v₁ v₂ => isLevelDefEqS u₁ v₁ <&&> isLevelDefEqS u₂ v₂
  | _, _ =>
    if (← tryAssignLevelMVar u v <||> tryAssignLevelMVar v u) then
      return true
    else
      tryNormalizeFirst do
        -- `?u+1 =?= max (a+1) (b+1)` arises from `max` constraints postponed by `processLevelCore`.
        if let .succ u := u then
          if let some v := decLevel? v then
            return (← isLevelDefEqS u v)
        if let .succ v := v then
          if let some u := decLevel? u then
            return (← isLevelDefEqS u v)
        return false

/--
Structural definitional equality for lists of universe levels.
Returns `true` iff the lists have the same length and corresponding elements are structurally equal.
-/
def isLevelDefEqListS (us : List Level) (vs : List Level) : MetaM Bool := do
  match us, vs with
  | [],    []    => return true
  | [],    _::_  => return false
  | _::_,  []    => return false
  | u::us, v::vs => isLevelDefEqS u v <&&> isLevelDefEqListS us vs

/--
Context for structural definitional equality (`isDefEqS`).
-/
structure DefEqM.Context where
  unify : Bool := true
  /--
  If `zetaDelta` is `true`, then zeta-delta reduction is allowed.
  That is, `isDefEqS` can unfold `x` if the local context contains `(x : t := v)`.
  -/
  zetaDelta : Bool := true
  /--
  The next declaration index at the entry point of `isDefEqS`.
  This information is used to decide whether an application is a Miller pattern or not.
  -/
  lctxInitialNextIndex : Nat := 0
  /--
  If `unify` is `false`, it contains which variables can be assigned.
  They must not occur in the values assigned to them. This holds when matching because the values
  come from the target term, which is created before them. `DefEqM.occursCheck` relies on this invariant.
  -/
  mvarsNew : Array MVarId := #[]
  /--
  If a metavariable is in this collection, when we perform the assignment `?m := v`,
  we must check whether their types are compatible.
  -/
  mvarsToCheckType : Array MVarId := #[]
  /-- Metavariables with smaller declaration indices predate this match/unification. -/
  mvarCounterSaved : Nat := 0

/-- State for structural definitional equality (`isDefEqS`). -/
structure DefEqM.State where
  /--
  Whether unification may have assigned an expression metavariable whose declaration index is below
  `DefEqM.Context.mvarCounterSaved`. Such assignments can leave fresh rule arguments undetermined,
  so `BackwardRule.apply` must check for goals omitted from its precomputed `resultPos`.

  The initial value includes earlier phases of pattern unification; once set, the flag stays true.
  `DefEqM.assign` records these assignments directly. `isDefEqTypes` sets the flag conservatively
  when the matched term's type contains expression metavariables. See
  `MatchUnifyResult.assignedOld` for an example of the missing goals this detects.
  -/
  assignedOld : Bool := false

abbrev DefEqM := ReaderT DefEqM.Context StateRefT DefEqM.State SymM

/--
Structural definitional equality. It is much cheaper than `isDefEq`.

This function is the main loop of `isDefEqS`
-/
@[extern "lean_sym_def_eq"] -- Forward definition
opaque isDefEqMain : Expr → Expr → DefEqM Bool

abbrev DefEqM.run (unify := true) (zetaDelta := true) (mvarsNew : Array MVarId := #[])
    (mvarsToCheckType : Array MVarId := #[]) (mvarCounterSaved := 0) (assignedOld := false)
    (x : DefEqM α) : SymM (α × DefEqM.State) := do
  let lctx ← getLCtx
  let lctxInitialNextIndex := lctx.decls.size
  x { zetaDelta, lctxInitialNextIndex, unify, mvarsNew, mvarsToCheckType, mvarCounterSaved }
    |>.run { assignedOld }

def noPending : UnifyM Bool := do
  let s ← get
  return s.ePending.isEmpty && s.uPending.isEmpty && s.iPending.isEmpty

def instantiateLevelParamsS (e : Expr) (paramNames : List Name) (us : List Level) : SymM Expr := do
  /-
  We do not assume `e` is maximally shared.
  **Note:** We disable checks here because `e` may contain loose bound variables,
  and the repair procedure only works on closed terms. This is ok because this
  function only creates temporary terms for performing definitional equality tests
  and synthesizing instances (see `mkPreResult`). These terms are not internalized;
  terms that survive into the goal go through checked entry points.
  -/
  shareCommonWithoutChecks (e.instantiateLevelParams paramNames us)

inductive MkPreResultResult where
  | failed
  /--
  `instMVars` are the metavariables created for instance arguments that `trySynthInstance` could
  not discharge. They may still be assigned while processing pending constraints; any that remain
  unassigned mean the pattern was not fully instantiated (see `main`).
  `newMVars` are all the metavariables created for unassigned pattern variables, including
  `instMVars`.
  -/
  | success (mvarsToCheckType : Array MVarId) (instMVars : Array MVarId) (newMVars : Array MVarId)

/--
Similar to `isDefEqTypes`, but at `UnifyM`.
Helper function for checking whether types `α` and `β` are definitionally equal during unification/matching.
-/
def isDefEqTypes' (α β : Expr) : UnifyM Bool := do
  if β.hasExprMVar then
    -- Approximation: If `β` has metavariables, we assume we may assign old metavariables.
    modify fun s => { s with assignedOld := true }
  withImplicit <| isDefEq α β

def mkPreResult : UnifyM MkPreResultResult := do
  let us ← (← get).uAssignment.toList.mapM fun
    | some val => pure val
    | none => mkFreshLevelMVar
  let pattern := (← read).pattern
  let varTypes := pattern.varTypes
  let eAssignment := (← get).eAssignment
  let tPending := (← get).tPending
  let mut args := #[]
  let mut mvarsToCheckType := #[]
  let mut instMVars := #[]
  let mut newMVars := #[]
  for h : i in *...eAssignment.size do
    if let .some val := eAssignment[i] then
      if tPending.contains i then
        let type := varTypes[i]!
        let type ← instantiateLevelParamsS type pattern.levelParams us
        let type ← instantiateRevBetaS type args
        let valType ← Sym.inferType val
        -- **Note**: we have to use the default `isDefEq` because the type of `val`
        -- is not necessarily normalized.
        unless (← isDefEqTypes' type valType) do
          return .failed
      args := args.push val
    else
      let type := varTypes[i]!
      let type ← instantiateLevelParamsS type pattern.levelParams us
      let type ← instantiateRevBetaS type args
      if Pattern.isInstance pattern i then
        if let .some val ← trySynthInstance type then
          args := args.push (← shareCommon val)
          continue
      let mvar ← mkFreshExprMVar type
      let mvar ← shareCommon mvar
      newMVars := newMVars.push mvar.mvarId!
      if Pattern.isInstance pattern i then
        -- Synthesis failed above; record the placeholder so `main` can verify it gets resolved.
        instMVars := instMVars.push mvar.mvarId!
      if let some mask := (← read).pattern.checkTypeMask? then
        if mask[i]! then
          mvarsToCheckType := mvarsToCheckType.push mvar.mvarId!
      args := args.push mvar
  modify fun s => { s with args, us }
  return .success mvarsToCheckType instMVars newMVars

def processPendingLevel : UnifyM Bool := do
  let uPending := (← get).uPending
  if uPending.isEmpty then return true
  let pattern := (← read).pattern
  let us := (← get).us
  for (u, v) in uPending do
    let u := u.instantiateParams pattern.levelParams us
    unless (← isLevelDefEqS u v) do
      return false
  return true

def processPendingInst : UnifyM Bool := do
  let iPending := (← get).iPending
  if iPending.isEmpty then return true
  let pattern := (← read).pattern
  let us := (← get).us
  let args := (← get).args
  for (t, s) in iPending do
    let t ← instantiateLevelParamsS t pattern.levelParams us
    let t ← instantiateRevBetaS t args
    let s ← if s.hasMVar then instantiateMVarsS s else pure s
    let ok ← if isSameExpr t s then Sym.isDefEqI t s else
      Profile.measure (fun _ => "unify: distinct instance pair") (Sym.isDefEqI t s)
    unless ok do
      return false
  return true

def processPendingExpr (mvarsToCheckType : Array MVarId) : UnifyM Bool := do
  let ePending := (← get).ePending
  if ePending.isEmpty then return true
  let pattern := (← read).pattern
  let us := (← get).us
  let args := (← get).args
  let unify := (← read).unify
  let zetaDelta := (← read).zetaDelta
  -- **Note**: An arg can also be a metavariable *occurring in the target term* (bound to a
  -- pattern variable). Those must not be assignable: assignments made here are discarded by
  -- `withNewMCtxDepth` at `Theorem.rewrite`, and a match depending on them would be bogus.
  -- Only metavariables created by this match (index ≥ `mvarCounterSaved`) are assignable.
  let mvarCounterSaved := (← read).mvarCounterSaved
  let mctx ← getMCtx
  let mvarsNew := if unify then #[] else args.filterMap fun
    | .mvar mvarId =>
      match mctx.findDecl? mvarId with
      | some decl => if decl.index ≥ mvarCounterSaved then some mvarId else none
      | none => none
    | _ => none
  let (result, state) ← DefEqM.run unify zetaDelta mvarsNew mvarsToCheckType mvarCounterSaved
      (assignedOld := (← get).assignedOld) do
    for (t, s) in ePending do
      let t ← instantiateLevelParamsS t pattern.levelParams us
      let t ← instantiateRevBetaS t args
      unless (← isDefEqMain t s) do
        return false
    return true
  modify fun s => { s with assignedOld := state.assignedOld }
  return result

def processPending (mvarsToCheckType : Array MVarId) : UnifyM Bool := do
  if (← noPending) then
    return true
  else
    processPendingLevel <&&> processPendingExpr mvarsToCheckType <&&> processPendingInst

abbrev UnifyM.run (pattern : Pattern) (unify : Bool) (zetaDelta : Bool) (k : UnifyM α) : SymM α := do
  let eAssignment := pattern.varTypes.map fun _ => none
  let uAssignment := pattern.levelParams.toArray.map fun _ => none
  let mvarCounterSaved := (← getMCtx).mvarCounter
  k { unify, zetaDelta, pattern, mvarCounterSaved } |>.run' { eAssignment, uAssignment }

def mkResult (unresolvedInsts : Array MVarId) : UnifyM MatchUnifyResult := do
  let s ← get
  return { s with unresolvedInsts }

/--
Instantiates the types of the metavariables in `newMVars` (see `mkPreResult`) that are still
unassigned, e.g., the new goals of `BackwardRule.apply`. `mkPreResult` builds their types before the
pending constraints are processed, and processing them may assign the metavariables these types
mention. Example: `le_forall` has pattern `p ⊑ ∀ x : β, q x`, and the `∀` is a pending constraint.
Thus, the goal `?h : ∀ x : ?β, p ⊑ ?q x` is created before `?β` and `?q` are assigned.
-/
def instantiateNewMVarTypes (newMVars : Array MVarId) : SymM Unit := do
  for mvarId in newMVars do
    if (← notM mvarId.isAssigned) then
      let type := (← mvarId.getDecl).type
      let type' ← instantiateMVarsS type
      unless isSameExpr type type' do
        mvarId.setType type'

def main (p : Pattern) (e : Expr) (unify : Bool) (zetaDelta : Bool) : SymM (Option (MatchUnifyResult)) :=
  UnifyM.run p unify zetaDelta do
    unless (← process p.pattern e <&&> processDelayedLevels) do return none
    match (← mkPreResult) with
    | .failed => return none
    | .success mvarsToCheckType instMVars newMVars =>
      unless (← processPending mvarsToCheckType) do return none
      -- An instance may still be assigned while processing pending constraints; report only those
      -- that remain unresolved so the caller decides whether that is fatal.
      let unresolvedInsts ← instMVars.filterM fun m => return !(← m.isAssigned)
      instantiateNewMVarTypes newMVars
      return some (← mkResult unresolvedInsts)

/--
Attempts to unify expression `e` against pattern `p`, allowing metavariables in `e`.

Returns `some result` if unification succeeds, where `result` contains:
- `us`: Level assignments for the pattern's universe variables
- `args`: Expression assignments for the pattern's bound variables

Unlike `match?`, this handles terms containing metavariables by deferring
constraints to Phase 2 unification. Use this when matching against goal
expressions that may contain unsolved metavariables.

Instance arguments are synthesized (or assigned by unification). Any that cannot be resolved are
reported in `MatchUnifyResult.unresolvedInsts` rather than silently left as loose metavariables in
`args`. Proof arguments are skipped via proof irrelevance.

Metavariables of `e` may be assigned even if unification fails. Callers that discard the result must
restore the metavariable context (see `BackwardRule.apply`).
-/
public def Pattern.unify? (p : Pattern) (e : Expr) (zetaDelta := true) : SymM (Option (MatchUnifyResult)) :=
  main p e (unify := true) (zetaDelta := zetaDelta)

/--
Creates a value to assign to input goal metavariable using unification result.

Handles both constant expressions (common case, avoids `instantiateLevelParams`)
and general expressions.
-/
def mkValue (expr : Expr) (pattern : Pattern) (result : MatchUnifyResult) : Expr :=
  if let .const declName [] := expr then
    mkAppN (mkConst declName result.us) result.args
  else
    mkAppN (expr.instantiateLevelParams pattern.levelParams result.us) result.args

/-- Returns an unassigned argument metavariable created by this application. -/
def getNewGoal? (arg : Expr) (mvarCounter : Nat) : MetaM (Option MVarId) := do
  let .mvar mvarId := arg | return none
  if (← mvarId.isAssigned) || (← mvarId.getDecl).index < mvarCounter then return none
  return some mvarId

/-- Recovers argument goals not determined by unification, placing non-dependent goals first. -/
def collectNewGoals (args : Array Expr) (mvarCounter : Nat) : SymM (List MVarId) := do
  let mvarIds ← args.filterMapM (getNewGoal? · mvarCounter)
  let types ← mvarIds.mapM fun mvarId => return (← mvarId.getDecl).type
  let mut nonDeps := #[]
  let mut deps := #[]
  for mvarId in mvarIds do
    if types.any (fun type => (type.findMVar? (· == mvarId)).isSome) then
      deps := deps.push mvarId
    else
      nonDeps := nonDeps.push mvarId
  return (nonDeps ++ deps).toList

/--
Applies a backward rule to a goal, returning new subgoals.

1. Unifies the goal type with the rule's pattern
2. Assigns the goal metavariable to the theorem application
3. Returns argument metavariables as new goals, possibly including assigned ones

Returns `.failed` if unification fails, or if an instance argument could not be synthesized.
When returning `.failed`, the metavariable context is restored.
-/
public def BackwardRule.apply (mvarId : MVarId) (rule : BackwardRule) : SymM ApplyResult := mvarId.withContext do
  let decl ← mvarId.getDecl
  let mctx ← getMCtx
  if let some result ← Pattern.unify? rule.pattern decl.type then
    -- `mkResultPos` omits instance arguments from `resultPos`, assuming type class resolution
    -- discharges them. An instance that could not be resolved is not a subgoal, so assigning the
    -- goal anyway would leave a loose instance metavariable in the proof term (surfacing later as a
    -- kernel unresolved-metavariable error). Report the rule as inapplicable instead.
    if result.unresolvedInsts.isEmpty then
      mvarId.assign (mkValue rule.expr rule.pattern result)
      -- Assigning a target metavariable can leave conclusion arguments undetermined.
      if result.assignedOld then
        return .goals (← collectNewGoals result.args mctx.mvarCounter)
      else
        return .goals <| rule.resultPos.map fun i =>
          result.args[i]!.mvarId!
  -- Undo the assignments made by `unify?`.
  setMCtx mctx
  return .failed

open Lean.Elab.Tactic.VCGen in
/--
`VCGenM` wrapper around `BackwardRule.apply`. Behaves identically to
`rule.apply goal` unless the application fails and `Context.debug` is on.
In that case it retries on a fresh metavariable whose type is the
`unfoldReducible`-normalized goal type. If the retry succeeds, an earlier
step forgot a normalization; we throw a hard error pointing at the rule and
the missing reduction.

`ruleDesc?` describes the rule for debug output. When `none`, the description
is reconstructed from `rule.expr.getAppFn` — works for the common case of a
constant rule. Pass a custom message for dynamically-built rules.

Designed for dot notation: `rule.applyChecked goal`. Requires
`open Lean.Elab.Tactic.VCGen` in scope so that the dot lookup resolves.
-/
public def BackwardRule.applyChecked (rule : BackwardRule) (goal : MVarId)
    (ruleDesc? : Option MessageData := none) : VCGenM ApplyResult := do
  let r ← BackwardRule.apply goal rule
  match r with
  | .goals _ => return r
  | .failed =>
    unless (← read).debug do return r
    let originalType ← goal.getType
    let normalized ← unfoldReducible originalType
    if normalized == originalType then return r
    let succeeded ← Lean.Meta.withoutModifyingMCtx do
      let goal' ← Meta.mkFreshExprSyntheticOpaqueMVar normalized
      match ← BackwardRule.apply goal'.mvarId! rule with
      | .goals _ => return true
      | .failed => return false
    if succeeded then
      let ruleDesc := ruleDesc?.getD <|
        match rule.expr.getAppFn with
        | .const declName _ => m!"`{.ofConstName declName}`"
        | _ => m!"<rule constructed from expression>"
      throwError m!"[vcgen +debug] BackwardRule {ruleDesc} failed to \
        apply to:{indentExpr originalType}\nbut succeeded after `unfoldReducible`-\
        normalization to:{indentExpr normalized}\nAn earlier step is missing a normalization. \
        Re-run with `set_option pp.all true` to see the structural difference."
    return r


end Distillery.Tactic.Distill.SymUnify
