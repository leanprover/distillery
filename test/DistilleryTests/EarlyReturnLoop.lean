import Distillery

/-!
# Loops with an early return

`find p n` returns the first `i < n` with `p i`, or `n` if no such `i` exists.

`distill` abstracts the loop of `findSt` with `RefSpec.forIn_fixLoop_earlyReturn`. The program
`findSt` returns from the loop by `return`. `distill` abstracts the loop of `findEx` with
`RefSpec.forIn_fixLoop_exit_earlyReturn`. The program `findEx` returns by `throw`.

`vcgen` proves a triple about each synthesized program with `Spec.forIn_fixLoop_earlyReturn`. The
test guards that the abstract program of both rules matches this spec.
-/

open Std.WP Lean.Order Distillery

set_option experimental.vcgen true

namespace DistilleryTests.EarlyReturnLoop

@[local distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq :=
  fun _ => rfl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] theorem abs_test {p : Nat → Bool} {c a : Nat} {P : Prop}
    (h : PureRefinement c a P Eq) : PureRefinement (p c = true) (p a = true) P Eq :=
  fun hP => by rw [h hP]

noncomputable def findSt (p : Nat → Bool) (n : Nat) : StateT Nat Demonic Nat := do
  let mut i := 0
  while' i < n do
    if p i then return i
    i := i + 1
  return n

distill_def findStA (p : Nat → Bool) (n : Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (findSt p n) ⪯[Concretization.ofStateRepr id] findStA
    ⦃fun c a _ => PureRefinement c a True Eq⦄
  using [findSt]

/--
info: def DistilleryTests.EarlyReturnLoop.findStA : (Nat → Bool) → Nat → StateT Nat Demonic Nat :=
fun p n => do
  let mut r := (none, 0)
  repeat'
    if r.snd < n then
      if p r.snd = true then
        r := (some r.snd, r.snd)
        break
      else
        have i : Nat := r.snd + 1
        r := (none, i)
    else
      r := (none, r.snd)
      break
  match r.fst with
    | some a => fun a_1 => pure a a_1
    | none => pure n
-/
#guard_msgs (whitespace := lax) in
#print findStA

example (p : Nat → Bool) (n : Nat) :
    ⦃fun _ => True⦄ findStA p n ⦃fun r _ => r ≤ n ∧ (r < n → p r)⦄ := by
  vcgen [findStA]
    invariants
    · WhileInvariant.mk fun (_ : Bool) (i : Nat) (_ : Nat) => i ≤ n
    · Variant.ofMeasure fun (s : Option Nat × Nat) => n - s.2
    with finish

noncomputable def findEx (p : Nat → Bool) (n : Nat) : ExceptT Nat (StateT Nat Demonic) Unit :=
  forIn FixLoop.mk 0 (fun _ i =>
    if i < n then
      if p i then throw i
      else pure (ForInStep.yield (i + 1))
    else pure (ForInStep.done i)) >>= fun _ => throw n

distill_def findExA (p : Nat → Bool) (n : Nat) : Demonic Nat from
  ⦃(⊤ : Nat → Prop)⦄ (findEx p n) ⪯[Concretization.dropState] findExA
    ⦃fun _ _ _ => False; estack⟨fun e a _ => PureRefinement e a True Eq⟩⦄
  using [findEx]

/--
info: def DistilleryTests.EarlyReturnLoop.findExA : (Nat → Bool) → Nat → Demonic Nat :=
fun p n => do
  let mut r := (none, 0)
  repeat'
    if r.snd < n then
      if p r.snd = true then
        r := (some r.snd, r.snd)
        break
      else
        r := (none, r.snd + 1)
    else
      r := (none, r.snd)
      break
  match r.fst with
    | some a => pure a
    | none => pure n
-/
#guard_msgs (whitespace := lax) in
#print findExA

example (p : Nat → Bool) (n : Nat) : ⦃True⦄ findExA p n ⦃fun r => r ≤ n ∧ (r < n → p r)⦄ := by
  vcgen [findExA]
    invariants
    · WhileInvariant.mk fun (_ : Bool) (i : Nat) => i ≤ n
    · Variant.ofMeasure fun (s : Option Nat × Nat) => n - s.2
    with finish

end DistilleryTests.EarlyReturnLoop
