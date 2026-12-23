module

public meta import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Printing monad lifts

With `Distillery` open, monad lifts print as the lifted computation, the way the `do` elaborator
inserts them.
-/

public meta section

namespace Distillery

@[scoped app_unexpander liftM] def unexpandLiftM : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

@[scoped app_unexpander MonadLiftT.monadLift] def unexpandMonadLift : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

end Distillery
