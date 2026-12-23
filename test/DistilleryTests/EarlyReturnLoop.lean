import Distillery

/-!
# Loops with an early return

`find p n` returns the first `i < n` with `p i`, or `n` if no such `i` exists.

`distill` abstracts the loop of `findSt` with `RefSpec.forIn_fixLoop_earlyReturn`. The program
`findSt` returns from the loop by `return`. `distill` abstracts the loop of `findEx` with
`RefSpec.forIn_fixLoop_exit_earlyReturn`. The program `findEx` has the counter in the state and
returns by `throw`.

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
  using [findSt, RefSpec.forIn_fixLoop_earlyReturn (CM := StateT Nat Demonic) (AM := StateT Nat Demonic) (AV := Nat)
    (fun _ X => Concretization.ofStateRepr_pred_iSup id X)
    (fun c _ a => PureRefinement c a True Eq) _]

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
  forIn FixLoop.mk () (fun _ _ => do
    let i ← get
    if i < n then
      if p i then throw i
      else
        set (i + 1)
        pure (ForInStep.yield ())
    else pure (ForInStep.done ())) >>= fun _ => throw n

variable {α β : Type} {Q : α → β → Nat → Prop} {E : (Nat → β → Nat → Prop) × EStack⟨⟩} {b : Demonic β}

@[local distill high] theorem RefSpec.get {k : Nat → ExceptT Nat (StateT Nat Demonic) α} (a : Nat) :
    ⦃fun s => PureRefinement s a True Eq ∧ wrp Concretization.dropState (k a) b Q E s⦄
      (MonadState.get >>= k) ⪯[Concretization.dropState] b ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  simp only [meet_apply, meet_prop_eq_and] at hs
  obtain ⟨⟨h, hk⟩, hb⟩ := hs
  cases h trivial
  exact wrp_transport (P := wrp Concretization.dropState (k a) b Q E) PartialOrder.rel_refl Qa Ea a
    (by simpa only [meet_apply, meet_prop_eq_and] using ⟨hk, hb⟩)

@[local distill high] theorem RefSpec.set {k : PUnit → ExceptT Nat (StateT Nat Demonic) α} (s' : Nat) :
    ⦃fun _ => wrp Concretization.dropState (k ⟨⟩) b Q E s'⦄
      (MonadStateOf.set s' >>= k) ⪯[Concretization.dropState] b ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] at hs
  exact wrp_transport (P := wrp Concretization.dropState (k ⟨⟩) b Q E) PartialOrder.rel_refl Qa Ea s'
    (by simpa only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] using hs)

distill_def findExA (p : Nat → Bool) (n : Nat) : Demonic Nat from
  ⦃fun s => PureRefinement s 0 True Eq⦄ (findEx p n) ⪯[Concretization.dropState] findExA
    ⦃fun _ _ _ => False; estack⟨fun e a _ => PureRefinement e a True Eq⟩⦄
  using [findEx, RefSpec.forIn_fixLoop_exit_earlyReturn (CM := ExceptT Nat (StateT Nat Demonic))
    (AM := Demonic) (AV := Nat) (γ := Concretization.dropState)
    (fun _ X _ h => by simpa [iSup_apply] using h)
    (fun _ s a => PureRefinement s a True Eq) _]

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
