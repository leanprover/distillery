import DistilleryTests.Regress.Split

/-!
# The abstract result type of a bind whose first part throws

In `progThrow`, the first part of the bind is `fail := throw "e"` of type `EM String`, so the continuation
`fun _ => throw "f"` is dead. The rule `RefSpec.bind` splits the hole of the abstract program into
`?x >>= ?k` with a fresh abstract result type `?AV` for `?x`. The rule `RefSpec.throw_ExceptT` assigns
`?x := throw "e"`, and no live goal fixes `?AV`. Before the run distills the dead continuation, it
assigns `?AV` the concrete result type `String`. The test pins this default of the deviation "one
worklist" of `dev/vcgen-fork.md`.

In `progThrowBool`, the goal fixes the abstract result type to `Bool`, and the concrete result type
is `Nat`. No continuation is dead, and the abstract program keeps the type of the goal.
-/

open Std.WP Lean.Order Distillery SplitTest

namespace ThrowResultTypeTest

abbrev EM := ExceptT String (StateT Nat Demonic)

def fail : EM String := throw "e"

def progThrow : EM Nat := do
  let _ ← fail
  throw "f"

distill_def progThrowA : EM Nat from
  ⦃fun _ => True⦄ progThrow ⪯[γ Nat] progThrowA ⦃fun _ _ _ => True; (fun e e' _ => e = e', estack⟨⟩)⦄
  using [progThrow, fail]

/--
info: def ThrowResultTypeTest.progThrowA : EM Nat :=
do
  let _ ← throw "e"
  throw "f"
-/
#guard_msgs in
#print progThrowA

example : progThrowA = progThrow := rfl

def progThrowBool : EM Nat := throw "e"

distill_def progThrowBoolA : EM Bool from
  ⦃fun _ => True⦄ progThrowBool ⪯[γ Nat] progThrowBoolA
    ⦃fun _ _ _ => True; (fun e e' _ => e = e', estack⟨⟩)⦄
  using [progThrowBool]

/--
info: def ThrowResultTypeTest.progThrowBoolA : EM Bool :=
throw "e"
-/
#guard_msgs in
#print progThrowBoolA

end ThrowResultTypeTest
