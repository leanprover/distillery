import Lean.Meta.Sym.SymM
import Distillery.WRP
import Distillery.Table
import Distillery.Tactic.Distill.Profile

/-!
# Goal metadata for `wrp` goals

`WRPApp` is the counterpart of `vcgen`'s `WPApp` for a goal `pre ⊑ wrp γ c a Q E s₁ … sₙ`. The
accessors carry the names of the `WPApp` accessors, so the translated modules use them unchanged:
`prog` is the concrete program `c`, `post` is the return relation `Q`, and `eposts` is the exception
relation `E`.
-/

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

/-- The monad `m` of the program type `m α` on the concrete (`side = 0`) or abstract (`side = 1`)
side, with its `MonadicWP m Pred EPosts` instance: read off a `WP` instance of the form
`instWPOfMonadicWP m Pred EPosts … α`, else synthesized for the head of the program type. `none` for
a program type that is not monadic, such as kraken's `Program`. -/
def monadOf? (info : WRPApp) (side : Nat) : MetaM (Option (Expr × Expr)) := do
  let inst := info.args[13 + side]!
  if inst.isAppOfArity ``Std.WP.instWPOfMonadicWP 7 then
    return some (inst.getAppArgs[0]!, inst.getAppArgs[5]!)
  let prog := info.args[side]!
  unless prog.isApp do return none
  let m := prog.appFn!
  let some ty ← observing? (mkAppOptM ``Std.WP.MonadicWP
      #[m, info.args[4 + side]!, info.args[6 + side]!, none, none])
    | return none
  return (← Profile.measure (fun _ => "rule construction: schematic synthInstance")
    (synthInstance? ty)).map (m, ·)

/-- The prefix with the abstract side replaced by fresh metavariables: the abstract value type, the
abstract `WP` instance `instWPOfMonadicWP m APred AEPosts po epo inst ?α`, and the abstract program.
The orders `po` and `epo` are the orders of the complete lattices of the goal, so that the instance
of a rule matches the instance of a goal syntactically. The concrete side stays as the goal spells
it. A rule built from it is specific to the goal's concrete program type and to the abstract monad,
and `abstractMVars` turns the metavariables into rule parameters. An abstract program type that is
not monadic is kept whole. -/
def schematic (info : WRPApp) : MetaM WRPApp :=
    Profile.measure (fun _ => "rule construction: schematic") do
  let mut args := info.args
  if let some (m, inst) ← info.monadOf? 1 then
    let v ← mkFreshExprMVar (← Meta.inferType args[3]!)
    let po ← mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder #[args[5]!, args[10]!]
    let epo ← mkAppOptM ``Lean.Order.CompleteLattice.toPartialOrder #[args[7]!, args[12]!]
    let instWP ← mkAppOptM ``Std.WP.instWPOfMonadicWP #[m, args[5]!, args[7]!, po, epo, inst, v]
    args := args.set! 3 v |>.set! 1 (mkApp m v) |>.set! 14 instWP
    -- The `EPostsConcretization` instance takes the abstract value type, and so does the type
    -- `ERels` of the exit layer. The instance at `v` is synthesized, so that a rule bakes in the
    -- instance arguments of a spec that depend on it, such as `PostFree` of `RefSpec.bind`. An
    -- `ERels` without `v` keeps the spelling of the goal, which the rule then matches syntactically.
    let instTy ← whnfR (← Meta.inferType args[16]!)
    if instTy.isAppOfArity ``Distillery.EPostsConcretization 10 then
      let ers ← mkFreshExprMVar (← Meta.inferType args[8]!)
      let clTy ← Meta.inferType args[15]!
      let cl ← mkFreshExprMVar (mkApp clTy.appFn! ers)
      let instArgs := instTy.getAppArgs |>.set! 2 v |>.set! 5 ers |>.set! 9 cl
      let ty := mkAppN instTy.getAppFn instArgs
      let inst ← match ← Profile.measure (fun _ => "rule construction: schematic synthInstance")
          (synthInstance? ty) with
        | some inst => pure inst
        | none => mkFreshExprMVar ty
      let ers ← instantiateMVars ers
      if ers.hasMVar then
        args := args.set! 8 ers |>.set! 15 (← instantiateMVars cl)
      args := args.set! 16 inst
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
