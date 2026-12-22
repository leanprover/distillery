module

public import Lean.Meta.Sym.SymM
public import Distillery.WRP
public import Distillery.Tactic.Distill.Profile

/-!
# Goal metadata for `wrp` goals

`WRPApp` is the counterpart of `vcgen`'s `WPApp` for a goal `pre ⊑ wrp γ c a Q E s₁ … sₙ`. The
accessors carry the names of the `WPApp` accessors, so the translated modules use them unchanged:
`prog` is the concrete program `c`, `post` is the return relation `Q`, and `eposts` is the exception
relation `E`.
-/

public section

open Lean Meta Sym

namespace Distillery.Tactic.Distill

/-- The metadata of a goal whose right-hand side is `wrp γ c a Q E s₁ … sₙ`. -/
structure WRPApp where
  /-- The whole `wrp` application, including the excess state arguments. -/
  expr : Expr
  /-- The `wrp` function head. -/
  head : Expr
  /-- The 22 core arguments of `wrp`, ending with `γ, c, a, Q, E`. -/
  args : Array Expr
  /-- The arguments after `wrp … E`, the concrete state arguments. -/
  excessArgs : Array Expr

namespace WRPApp

/-- The position of the concrete program `c` among the core arguments. -/
def progIdx : Nat := 18

/-- The concrete program type `CProg`. -/
def Prog (info : WRPApp) : Expr := info.args[0]!
/-- The concrete monad, obtained by dropping the value type of `CProg`. -/
def M (info : WRPApp) : Expr :=
  if info.args[0]!.isApp then info.args[0]!.appFn! else info.args[0]!
/-- The concrete value type `CVal`. -/
def Value (info : WRPApp) : Expr := info.args[2]!
/-- The abstract value type `AVal`. -/
def AValue (info : WRPApp) : Expr := info.args[3]!
/-- The concrete assertion type `CPred`. -/
def Pred (info : WRPApp) : Expr := info.args[4]!
/-- The exception relation type `ERels`. -/
def EPosts (info : WRPApp) : Expr := info.args[8]!
/-- The concrete `WP` instance. -/
def instWP (info : WRPApp) : Expr := info.args[13]!
/-- The concrete program `c`. -/
def prog (info : WRPApp) : Expr := info.args[18]!
/-- The abstract program `a`. -/
def abs (info : WRPApp) : Expr := info.args[19]!
/-- The return relation `Q`. -/
def post (info : WRPApp) : Expr := info.args[20]!
/-- The exception relation `E`. -/
def eposts (info : WRPApp) : Expr := info.args[21]!

/-- The arguments that the `Shim` lemmas take before the concrete program: the 18 arguments of
`wrp` before `c`, then `a`. -/
def lemmaPrefix (info : WRPApp) : Array Expr := (info.args.take 18).push info.args[19]!

-- The `EPostsConcretization` instance `inst` at the abstract value type `v`. Each instance head
-- binds the abstract value type after every binder that does not depend on it
-- (`Distillery/EPostsConcretization.lean`). For `inst = f a₁ … aₙ` with the abstract value type
-- `aₖ`, the result is `f a₁ … aₖ₋₁ v b₁ … bⱼ`, where `bᵢ` is the instance `aₖ₊ᵢ` at `v`.
partial def ePostsInstAt? (inst v : Expr) : MetaM (Option Expr) := do
  let .const .. := inst.getAppFn | return none
  let args := inst.getAppArgs
  forallBoundedTelescope (← Meta.inferType inst.getAppFn) args.size fun xs body => do
    unless xs.size == args.size do return none
    let body ← whnfR body
    unless body.isAppOfArity ``Distillery.EPostsConcretization 10 do return none
    let some k := xs.idxOf? body.getAppArgs[2]! | return none
    let mut args' := (args.take k).push v
    for h : i in [k + 1:args.size] do
      let ty := (← Meta.inferType xs[i]!).replaceFVars (xs.take i) args'
      let ty ← whnfR ty
      unless ty.isAppOfArity ``Distillery.EPostsConcretization 10 do return none
      let some b ← ePostsInstAt? args[i] v | return none
      unless (← whnfR (← Meta.inferType b)) == ty do return none
      args' := args'.push b
    return some (mkAppN inst.getAppFn args')

/-- The prefix with the abstract side replaced by fresh metavariables: the abstract value type `?v`,
the abstract `WP` instance, the abstract program, and the `EPostsConcretization` instance at `?v`.
The abstract program type `m α` of the goal becomes `m ?v`.

The goal's `WP` instance `instWPOfMonadicWP m APred AEPosts po' epo' inst α` becomes
`instWPOfMonadicWP m APred AEPosts po epo inst ?v`. The orders `po` and `epo` are the orders of the
complete lattices of the goal, so that the instance of a rule matches the instance of a goal
syntactically. Every other `WP` instance becomes a metavariable, which the unification with the
spec assigns. The `EPostsConcretization` instance at `?v` comes from `ePostsInstAt?`, and the type
`ERels` follows it when it depends on `?v`, as for the exit layer. Without such an instance, it is a
metavariable as well.

The concrete side stays as the goal spells it. A rule built from it is specific to the goal's
concrete program type and to the abstract monad, and `abstractMVars` turns the metavariables into
rule parameters. An abstract program type that is not of the form `m AVal` is kept whole. -/
def schematic (info : WRPApp) : MetaM WRPApp :=
    Profile.measure (fun _ => "rule construction: schematic") do
  let mut args := info.args
  let aProg := args[1]!
  if aProg.isApp && aProg.appArg! == args[3]! then
    let m := aProg.appFn!
    let v ← mkFreshExprMVar (← Meta.inferType args[3]!)
    let inst := args[14]!
    let instWP ← if inst.isAppOfArity ``Std.WP.instWPOfMonadicWP 7 then
        let po ← mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder #[args[5]!, args[10]!]
        let epo ← mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder #[args[7]!, args[12]!]
        mkAppOptM ``Std.WP.instWPOfMonadicWP
          #[m, args[5]!, args[7]!, po, epo, inst.getAppArgs[5]!, v]
      else
        let ty ← Meta.inferType inst
        mkFreshExprMVar (mkAppN ty.getAppFn (ty.getAppArgs.set! 0 (mkApp m v) |>.set! 1 v))
    args := args.set! 3 v |>.set! 1 (mkApp m v) |>.set! 14 instWP
    let instTy ← whnfR (← Meta.inferType args[16]!)
    if instTy.isAppOfArity ``Distillery.EPostsConcretization 10 then
      if let some inst ← ePostsInstAt? args[16]! v then
        let instTy ← whnfR (← Meta.inferType inst)
        let ers := instTy.getAppArgs[5]!
        if ers.hasAnyMVar (· == v.mvarId!) then
          args := args.set! 8 ers |>.set! 15 instTy.getAppArgs[9]!
        args := args.set! 16 inst
      else
        let ers ← mkFreshExprMVar (← Meta.inferType args[8]!)
        let clTy ← Meta.inferType args[15]!
        let cl ← mkFreshExprMVar (mkApp clTy.appFn! ers)
        let instArgs := instTy.getAppArgs |>.set! 2 v |>.set! 5 ers |>.set! 9 cl
        args := args.set! 8 ers |>.set! 15 cl |>.set! 16
          (← mkFreshExprMVar (mkAppN instTy.getAppFn instArgs))
  args := args.set! 19 (← mkFreshExprMVar (userName := `a) args[1]!)
  return { info with args, expr := mkAppN info.head (args ++ info.excessArgs) }

end WRPApp

/-- The `wrp` metadata of `rhs`, or `none` when `rhs` is not a `wrp` application. -/
def isWRPApp? (rhs : Expr) : Option WRPApp :=
  rhs.withApp fun head args =>
    if head.isConstOf ``Distillery.wrp && args.size ≥ 22 then
      some { expr := rhs, head, args := args.take 22, excessArgs := args.drop 22 }
    else
      none

end Distillery.Tactic.Distill
