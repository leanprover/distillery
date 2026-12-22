module

public import Distillery.Tactic.Distill.Command

/-!
# A module that imports only the tactic

The module imports only `Distillery.Tactic.Distill.Command`. `Command` and `Frontend` import each
module of `Distillery` by `public import` and by `public meta import`, so the definitions of the
module see the library at elaboration time and in compiled code. The definition `coll` is compiled
code that names `FixLoop.mk`, and `distill_def` synthesizes `thrower` from the spec `throw3`.
-/

open Std.WP Lean.Order Distillery

namespace ModuleClientTest

def coll : FixLoop := FixLoop.mk

@[distill] theorem throw3 (ea : Nat) {Q : Nat → Nat → Prop} :
    ⦃(3 = ea : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id]
      (MonadExceptOf.throw ea : Except Nat Nat) ⦃Q; fun ec ea => ec = ea⦄ :=
  ⟨RefSpec.throw_Except 3 ea⟩

distill_def thrower : Except Nat Nat from
  ⦃(⊤ : Prop)⦄ (MonadExceptOf.throw 3 : Except Nat Nat) ⪯[Concretization.id] thrower
    ⦃(⌜· = ·⌝); fun ec ea => ec ≤ ea⦄
  with finish

example : thrower = (MonadExceptOf.throw 3 : Except Nat Nat) := rfl

end ModuleClientTest
