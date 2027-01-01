module

public import Distillery.Concretization
public meta import Distillery.Concretization
public meta import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Printing monad lifts and concretizations

With `Distillery` open, monad lifts print as the lifted computation, the way the `do` elaborator
inserts them. The concretization `ofStateReprT st Concretization.id` prints as `ofStateRepr st`.
-/

public meta section

namespace Distillery

@[scoped app_unexpander liftM] def unexpandLiftM : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

@[scoped app_unexpander MonadLiftT.monadLift] def unexpandMonadLift : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

open Lean PrettyPrinter.Delaborator SubExpr in
@[scoped app_delab Concretization.ofStateReprT] def delabOfStateReprT : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity ``Concretization.ofStateReprT 8 && e.appArg!.isAppOf ``Concretization.id
  let st ← withAppFn <| withAppArg delab
  let f := mkIdent (← unresolveNameGlobal ``Concretization.ofStateRepr)
  `($f $st)

end Distillery
