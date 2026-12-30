module

public import Distillery.Tactic.Distill.Shim
import Lean.Meta.WHNF
import Lean.Meta.Sym.InstantiateMVarsS

/-!
# The pair patterns of an assertion

A user states an invariant about several loop variables with a pattern, such as
`fun done c (i, s) => c = (i, s) ∧ i ≤ n`. The assertion is then a `match` on the loop value. If the loop
value is a bound variable, `introPairPattern?` introduces its components under the names `i` and `s`. If
the loop value is a hole `?a`, `splitHoleDiscr?` assigns `(?x, ?y)` to `?a`. In both cases the `match`
reduces.
-/

public section

open Lean Meta Elab Tactic Sym Sym.Internal
open Lean.Elab.Tactic.VCGen
open Std.WP Lean.Order

namespace Distillery.Tactic.Distill

/-- The first result of `p` at a discriminant of the `match` at the head of `e`, with that `match`. A
`match` with no result reduces, and the search continues at its alternative: in
`match (0, 1) with | (l, h) => match x with | …`, it reaches the discriminant `x`. -/
partial def findDiscr? {α : Type} (e : Expr) (p : Expr → MetaM (Option α)) :
    MetaM (Option (α × MatcherApp)) := do
  let e := e.cleanupAnnotations.headBeta
  let some app ← Meta.matchMatcherApp? e | return none
  for d in app.discrs do
    if let some r ← p d.cleanupAnnotations then return some (r, app)
  let .reduced e ← Meta.reduceMatcher? e | return none
  findDiscr? e p

/-- The names of the pair pattern that an assertion about `x` in `G x` has, for the target `∀ x, G x`: for
the hint `binderNameHint x f φ` with `f := fun (i, s) t => φ'`, the names `i` and `s`. A hint `f` that is a
program is no assertion about `x`. -/
def pairPatternNames? (target : Expr) : MetaM (Option (Array Name)) :=
  Meta.forallTelescope target fun xs body => do
    let some x := xs[0]? | return none
    let some hint := body.find? fun e => e.isAppOfArity ``binderNameHint 6 && e.getArg! 3 == x &&
      endsIn (e.getArg! 1) (e.getArg! 2) | return none
    Meta.lambdaTelescope (← instantiateMVars (hint.getArg! 4)) fun ys φ => do
      let some y := ys[0]? | return none
      let some ((), app) ← findDiscr? φ fun d => return if d == y then some () else none | return none
      if app.discrs.size > 1 then return some #[`a, `b]
      return some (lambdaNames app.alts[0]!)
where
  /-- Whether `β` is `γ₁ → … → γₙ → α` for some `n ≥ 1`. -/
  endsIn : Expr → Expr → Bool
    | .forallE _ _ β _, α => β == α || endsIn β α
    | _, _ => false
  lambdaNames : Expr → Array Name
    | .lam n _ b _ => #[n] ++ lambdaNames b
    | _ => #[]

/-- Introduce the components of a tuple `x : A₁ × … × Aₙ` in the target `∀ x : Whole _, G x` of `goal`, if an
assertion about `x` in `G x` has a pattern `(x₁, …, xₙ)`. The new target is `G (x₁, …, xₙ)`. -/
def introPairPattern? (goal : MVarId) : VCGenM (Option MVarId) := goal.withContext do
  let target ← goal.getType
  let .forallE _ d body _ := target | return none
  let T := if d.isAppOfArity ``Whole 1 then d.appArg! else d
  unless T.isAppOfArity ``Prod 2 do return none
  let some names ← liftMetaM <| pairPatternNames? target | return none
  let (target', proj) ← liftMetaM <| split T names.toList body
  let g ← mkFreshExprSyntheticOpaqueMVar (← shareCommon target') (← goal.getTag)
  goal.assign (.lam `x d (mkAppN g (proj (.bvar 0))) .default)
  let names ← names.mapM fun n => do
    if isProgramName n then return n else Meta.mkFreshBinderNameForTactic n
  let .goal _ goal ← Sym.intros g.mvarId! names | return none
  return some goal
where
  /-- `∀ x₁ … xₙ, body (x₁, …, xₙ)`, and the components of a tuple. -/
  split (T : Expr) (names : List Name) (body : Expr) : MetaM (Expr × (Expr → Array Expr)) := do
    go T names #[] fun xs tuple proj => return (← mkForallFVars xs (body.instantiate1 tuple), proj)
  go (T : Expr) (names : List Name) (xs : Array Expr)
      (k : Array Expr → Expr → (Expr → Array Expr) → MetaM (Expr × (Expr → Array Expr))) :
      MetaM (Expr × (Expr → Array Expr)) := do
    match names, T with
    | n :: names@(_ :: _), .app (.app (.const ``Prod us) A) B =>
      withLocalDeclD n A fun x => go B names (xs.push x) fun xs tuple proj =>
        k xs (mkApp4 (mkConst ``Prod.mk us) A B x tuple) fun p =>
          #[mkApp3 (mkConst ``Prod.fst us) A B p] ++ proj (mkApp3 (mkConst ``Prod.snd us) A B p)
    | n :: _, _ => withLocalDeclD n T fun x => k (xs.push x) x fun p => #[p]
    | [], _ => withLocalDeclD `x T fun x => k (xs.push x) x fun p => #[p]

/-- Assign `(?x, ?y)` to an open hole `?a` of a pair type in `pre ⊑ match ?a with | (i, s) => φ`, so that
the `match` reduces to `φ` at `i := ?x` and `s := ?y`. The pattern determines the components: a hole
`?a : A × B × C` becomes `(?x, ?y)` for the pattern `(i, q)`, and `(?x, ?y, ?z)` for the pattern
`(i, (q, r))`. -/
partial def splitHoleDiscr? (goal : MVarId) (target : Expr) : VCGenM (Option MVarId) := goal.withContext do
  let_expr PartialOrder.rel _ _ _ rhs := target | return none
  let rhs ← if rhs.getAppFn.isMVar then instantiateMVarsS rhs else pure rhs
  let some h ← liftMetaM <| demandedHole? rhs | return none
  discard <| openPairHole h
  return some (← goal.replaceTargetDefEqFast (← instantiateMVarsS (← goal.getType)))
where
  /-- The hole `?a` such that an alternative of the `match` at the head of `e` takes `?a.1` or `?a.2`. -/
  demandedHole? (e : Expr) : MetaM (Option MVarId) := do
    let some app ← Meta.matchMatcherApp? e.cleanupAnnotations.headBeta | return none
    let alts ← app.alts.mapM fun alt => do mkFreshExprMVar (← Meta.inferType alt)
    let .reduced r ← Meta.reduceMatcher? { app with alts, remaining := #[] }.toExpr | return none
    for h in ← getMVars r do
      if (r.find? fun e => projOf? e == some (mkMVar h)).isSome && (← isPairHole h) then return some h
    let .reduced e ← Meta.reduceMatcher? app.toExpr | return none
    demandedHole? e
  projOf? : Expr → Option Expr
    | .proj ``Prod _ e => some e
    | e => (pairProj? e).map (·.2)

end Distillery.Tactic.Distill
