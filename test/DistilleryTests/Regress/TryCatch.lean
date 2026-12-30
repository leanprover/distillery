import Distillery

/-!
# Exception handlers

`RefSpec.tryCatch_ExceptT` and `RefSpec.tryCatch_Except` relate `tryCatch cx ch` to `tryCatch ax ah`. The
exception relation of `cx` and `ax` is the refinement of the handler `ch ec` by `ah ea`, so the
thrown values `ec` and `ea` are related inside the handlers. The local specs of `throw` relate the thrown
numbers by `Eq`, so the handler `fun e => …` is abstracted for a variable `e`. The `do` notation elaborates
`try … catch …` to `tryCatch`.
-/

open Std.WP Lean.Order Distillery

namespace DistilleryTests.TryCatch

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

@[local distill] theorem RefSpec.throwT (ec ea : Nat) {Q : Nat → Nat → Prop} {E : (Nat → Nat → Prop) × EStack⟨⟩} :
    ⦃PureRefinement ec ea True Eq ∧ E.1 ec ea⦄
      (throw ec : ExceptT Nat Demonic Nat) ⪯[Concretization.id] (throw ea : ExceptT Nat Demonic Nat) ⦃Q; E⦄ :=
  (RefSpec.throw_ExceptT ec ea).weaken_pre fun h => h.2

@[local distill] theorem RefSpec.throwE (ec ea : Nat) {Q : Nat → Nat → Prop} {E : Nat → Nat → Prop} :
    ⦃PureRefinement ec ea True Eq ∧ E ec ea⦄
      (throw ec : Except Nat Nat) ⪯[Concretization.id] (throw ea : Except Nat Nat) ⦃Q; E⦄ :=
  (RefSpec.throw_Except ec ea).weaken_pre fun h => h.2

noncomputable def catchT (n : Nat) : ExceptT Nat Demonic Nat := do
  try throw n
  catch e => throw (e + 1)

distill_def catchTA (n : Nat) : ExceptT Nat Demonic Nat from
  ⦃True⦄ (catchT n) ⪯[Concretization.id] catchTA
    ⦃fun a b => PureRefinement a b True Eq; estack⟨fun a b => PureRefinement a b True Eq⟩⦄
  using [catchT]

/--
info: def DistilleryTests.TryCatch.catchTA : Nat → ExceptT Nat Demonic Nat :=
fun n => tryCatch (throw n) fun n => throw (n + 1)
-/
#guard_msgs in
#print catchTA

def catchE (n : Nat) : Except Nat Nat := do
  try throw n
  catch e => pure (e + 1)

distill_def catchEA (n : Nat) : Except Nat Nat from
  ⦃True⦄ (catchE n) ⪯[Concretization.id] catchEA
    ⦃fun a b => PureRefinement a b True Eq; fun a b => PureRefinement a b True Eq⦄
  using [catchE]

/--
info: def DistilleryTests.TryCatch.catchEA : Nat → Except Nat Nat :=
fun n => tryCatch (throw n) fun n => pure (n + 1)
-/
#guard_msgs in
#print catchEA

end DistilleryTests.TryCatch
