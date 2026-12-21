import DistilleryTests.Regress.Split

/-!
# The instance of an abstract condition

The program `progNot` reads the state into `s` and splits on `¬s = 1`, whose instance is
`instDecidableNot`. The value solver abstracts the condition to `¬x = 1`, and the abstract `ite`
decides `¬x = 1` by the concrete instance at `x`: `instDecidableNot (instDecidableEqNat x 1)`.
Without the reconstruction, the abstract `ite` carried `Classical.propDecidable (¬x = 1)`. The
program `progLe` checks the same for the dependent `if` on `s ≤ 2`. In `progHave`, the condition
`¬s = offset` mentions the `have` variable `offset`, whose abstract variable has the type of a
metavariable that the run assigns to `Nat`. The abstract `ite` decides `¬x = offset'` by
`instDecidableNot (instDecidableEqNat x offset')`. Without the instantiation of that type, the
abstract `ite` carried `Classical.propDecidable`. The test pins the deviation "two-sided split" of
`dev/vcgen-fork.md`.
-/

open Lean Meta Std.WP Lean.Order Distillery SplitTest

namespace CondInstanceTest

@[distill_pure] distill_congr abs_not (¬ · : Prop → Prop)

@[distill_pure] distill_congr abs_le (· ≤ · : Nat → Nat → Prop)

@[distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

def progNot : SM Nat Unit := do let s ← get; if ¬s = 1 then set 0 else set s

distill_def progNotA : SM Nat Unit from
  ⦃fun _ => True⦄ progNot ⪯[γ Nat] progNotA ⦃fun _ _ _ => True⦄
  using [progNot]

def progLe : SM Nat Unit := do let s ← get; if _ : s ≤ 2 then set 0 else set s

distill_def progLeA : SM Nat Unit from
  ⦃fun _ => True⦄ progLe ⪯[γ Nat] progLeA ⦃fun _ _ _ => True⦄
  using [progLe]

def progHave (v : Nat) : SM Nat Unit := do
  let s ← get
  let offset := v + 1
  if ¬s = offset then set offset else set s

distill_def progHaveA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (progHave v) ⪯[γ Nat] progHaveA ⦃fun _ _ _ => True⦄
  using [progHave]

/--
info: @instDecidableNot (#0 = 1) (@instDecidableEqNat #0 1)
---
info: @Nat.decLe #0 2
---
info: @instDecidableNot (#1 = #0) (@instDecidableEqNat #1 #0)
-/
#guard_msgs in
run_meta do
  for n in [``progNotA, ``progLeA, ``progHaveA] do
    let some ci := (← getEnv).find? n | throwError "unknown constant {n}"
    ci.value!.forEach fun e => do
      if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
        logInfo m!"{e.getArg! 2}"

end CondInstanceTest
