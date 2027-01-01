import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.RefSpec.Loop
import Distillery.Tactic.Distill.Congr

/-!
# Loops over a collection with membership proofs

The loops `for h : x in xs` over a list, a range and an array, with and without a `return`, an exit layer
and a use of the proof `h`.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)
namespace Distillery.ForInMemTest
attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)

@[local distill_pure] theorem abs_range {n m : Nat} {P : Prop} (h : PureRefinement n m P Eq) :
    PureRefinement [0:n] [0:m] P Eq :=
  fun hP => congrArg (fun k => [0:k]) (h hP)

structure S where (x y : Nat)

noncomputable def sum (xs : List Nat) : StateT S Demonic Nat := do
  let mut r := 0
  for _h : x in xs do
    r := r + x
    modify fun s => { s with x := s.x + x, y := 0 }
  return r

distill_def sumA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (sum xs) ⪯[ofStateRepr S.x] sumA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [sum]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.sumA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let b ←
    forIn' xs 0 fun x _h b =>
        have r := b + x;
        do
        modify fun a => a + x
        pure (ForInStep.yield r)
  pure b
-/
#guard_msgs in
#print sumA

noncomputable def range : StateT S Demonic Nat := do
  let s ← get
  let mut r := 0
  for _h : i in [0:s.x] do
    r := r + i
    if r = 7 then return i
  return r

distill_def rangeA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ range ⪯[ofStateRepr S.x] rangeA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [range]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.rangeA : StateT Nat Demonic Nat :=
do
  let i ← get
  let r ←
    forIn' [:i] (none, 0) fun i_1 _h b =>
        have r := b.snd + i_1;
        if r = 7 then pure (ForInStep.done (some i_1, b.snd)) else pure (ForInStep.yield (none, r))
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print rangeA

noncomputable def check (xs : Array Nat) : ExceptT Nat (StateT S Demonic) Nat := do
  let mut r := 0
  for _h : x in xs do
    if x < 3 then throw x
    r := r + x
  return r

distill_def checkA (xs : Array Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (check xs) ⪯[ofStateRepr S.x] checkA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [check]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.checkA : Array Nat → StateT Nat Demonic Nat :=
fun xs => do
  let r ←
    forIn' xs (none, 0) fun x _h b =>
        have __do_jp := fun x_1 =>
          have r := b.snd + x;
          pure (ForInStep.yield (none, r));
        if x < 3 then pure (ForInStep.done (some x, b.snd)) else __do_jp PUnit.unit
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print checkA

/-! A loop that is the last statement, and a loop with a `return` under an exit layer. -/

noncomputable def each (xs : List Nat) : ExceptT Nat (StateT S Demonic) PUnit := do
  for _h : x in xs do
    if x < 3 then throw x

distill_def eachA (xs : List Nat) : StateT Nat Demonic PUnit from
  ⦃fun _ => True⦄ (each xs) ⪯[ofStateRepr S.x] eachA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ b _ => b = PUnit.unit, estack⟨⟩)⦄
  using [each]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.eachA : List Nat → StateT Nat Demonic PUnit :=
fun xs => do
  let r ←
    forIn' xs (none, PUnit.unit) fun x _h b =>
        if x < 3 then pure (ForInStep.done (some PUnit.unit, b.snd)) else pure (ForInStep.yield (none, PUnit.unit))
  match r.fst with
    | some a => pure a
    | none => pure PUnit.unit
-/
#guard_msgs in
#print eachA

/-! The rewrite with `bind_pure_unit` removes the code after the loop. -/

noncomputable def eachTail (xs : List Nat) : ExceptT Nat (StateT S Demonic) PUnit :=
  forIn' xs PUnit.unit fun x _ _ =>
    if x < 3 then (throw x : ExceptT Nat (StateT S Demonic) PUnit) >>= fun _ => pure (.yield PUnit.unit)
    else pure (.yield PUnit.unit)

example (xs : List Nat) : each xs = eachTail xs := by
  simp only [each, bind_pure_unit, eachTail]

distill_def eachTailA (xs : List Nat) : StateT Nat Demonic PUnit from
  ⦃fun _ => True⦄ (eachTail xs) ⪯[ofStateRepr S.x] eachTailA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ b _ => b = PUnit.unit, estack⟨⟩)⦄
  using [eachTail]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.eachTailA : List Nat → StateT Nat Demonic PUnit :=
fun xs => do
  let r ←
    forIn' xs (none, PUnit.unit) fun x hx b =>
        if x < 3 then pure (ForInStep.done (some PUnit.unit, b.snd)) else pure (ForInStep.yield (none, PUnit.unit))
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print eachTailA

noncomputable def find (xs : List Nat) : ExceptT Nat (StateT S Demonic) Nat := do
  for _h : x in xs do
    if x < 3 then throw x
    if x = 7 then return x
  return 0

distill_def findA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (find xs) ⪯[ofStateRepr S.x] findA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [find]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.findA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let r ←
    forIn' xs (none, PUnit.unit) fun x _h a =>
        have __do_jp := fun x_1 =>
          if x = 7 then pure (ForInStep.done (some x, a.snd)) else pure (ForInStep.yield (none, PUnit.unit));
        if x < 3 then pure (ForInStep.done (some x, a.snd)) else __do_jp PUnit.unit
  match r.fst with
    | some a => pure a
    | none => pure 0
-/
#guard_msgs in
#print findA

/-! The concrete body reads `xs[i]` with a proof of `i < xs.size` from `h`. -/

def read (xs : Array Nat) (i : Nat) : Nat := xs.getD i 0

@[local distill_pure] theorem abs_getElem {xs : Array Nat} {i j : Nat} (h : PureRefinement i j True Eq)
    (hi : i < xs.size) : PureRefinement xs[i] (read xs j) True Eq := by
  cases h.rel
  exact .of_rel (by simp [read, Array.getD, hi])

noncomputable def index (xs : Array Nat) : StateT S Demonic Nat := do
  let mut r := 0
  for h : i in [0:xs.size] do
    r := r + xs[i]
  return r

distill_def indexA (xs : Array Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (index xs) ⪯[ofStateRepr S.x] indexA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [index]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInMemTest.indexA : Array Nat → StateT Nat Demonic Nat :=
fun xs => do
  let b ←
    forIn' [:xs.size] 0 fun i h b =>
        have r := b + read xs i;
        pure (ForInStep.yield r)
  pure b
-/
#guard_msgs in
#print indexA

end Distillery.ForInMemTest
