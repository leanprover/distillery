module

public import Distillery.WRP
public import Distillery.PureRefinement.Basic
public import Distillery.Tactic.Distill.Shim

/-!
# Specs of the monad operations

The module registers the `@[distill]` specs of `pure`, `bind`, `>=>`, `throw` and `tryCatch` from
`Distillery.WRP`, and the `@[distill_pure]` rule `PureRefinement.punit` of the value `PUnit.unit`.
-/

public section

attribute [distill low] Distillery.RefSpec.pure
attribute [distill] Distillery.RefSpec.pure_forInStep
attribute [distill_pure] Distillery.PureRefinement.punit
attribute [distill] Distillery.RefSpec.bind Distillery.RefSpec.kleisli
attribute [distill low] Distillery.RefSpec.bind_exit
attribute [distill 50] Distillery.RefSpec.throw_exit
attribute [distill low] Distillery.RefSpec.throw_ExceptT
  Distillery.RefSpec.throw_Except Distillery.RefSpec.tryCatch_Except
