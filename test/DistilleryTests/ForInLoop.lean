import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab
import Distillery.Tactic.Distill.Congr

/-!
# Loops over a collection

The loops run over a list, an array or a range, whose `forIn` has an instance `PureForIn`. The abstract
loop runs over the abstract collection: for `[0:s.x]` and the entry `PureRefinement s.x i True Eq`, it is
`[0:i]`. The invariant gets the elements before and after the current position.

* `sum` and `range` have no exceptions. The first loop of `range` has a `break`.
* `find` returns from the loop.
* `ex` throws under an exit layer, and the abstract loop returns the thrown value. `exr` also returns.
* `unitLoop` throws, and the abstract loop throws too.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)
namespace Distillery.ForInTest
attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)
variable {k : Nat} {h : 0 < k} in
@[local distill_pure] distill_congr abs_range (fun a b => Std.Legacy.Range.mk a b k h)
@[local distill_pure] distill_congr abs_rco (fun (a b : Nat) => Std.Rco.mk a b)
structure S where (x y : Nat)

noncomputable def sum (xs : List Nat) : StateT S Demonic Nat := do
  let mut r := 0
  for x in xs do
    r := r + x
    modify fun s => { s with x := s.x + x, y := 0 }
  return r
distill_def sumA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (sum xs) ⪯[ofStateRepr S.x] sumA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [sum]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInTest.sumA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let b ←
    forIn xs 0 fun x b =>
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
  for i in [0:s.x] do
    r := r + i
    if r = 7 then break
  for i in 0...s.x do
    r := r + i
  return r
distill_def rangeA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ range ⪯[ofStateRepr S.x] rangeA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [range]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInTest.rangeA : StateT Nat Demonic Nat :=
do
  let i ← get
  let b ←
    forIn [:i] 0 fun i b =>
        have r := b + i;
        if r = 7 then pure (ForInStep.done r) else pure (ForInStep.yield r)
  let b ←
    forIn (0...i) b fun i b =>
        have r := b + i;
        pure (ForInStep.yield r)
  pure b
-/
#guard_msgs in
#print rangeA

noncomputable def find (xs : List Nat) : StateT S Demonic Nat := do
  let s ← get
  let mut r := 0
  for x in xs do
    if s.x < x then return x
    r := r + x
  return r
distill_def findA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (find xs) ⪯[ofStateRepr S.x] findA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [find]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInTest.findA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let i ← get
  let r ←
    forIn xs (none, 0) fun x b =>
        if i < x then pure (ForInStep.done (some x, b.snd))
        else
          have r := b.snd + x;
          pure (ForInStep.yield (none, r))
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print findA

noncomputable def ex (xs : List Nat) : ExceptT Nat (StateT S Demonic) Nat := do
  let s ← get
  let mut r := 0
  for x in xs do
    if s.x < x then throw x
    r := r + x
  return r
distill_def exA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (ex xs) ⪯[ofStateRepr S.x] exA 
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [ex]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInTest.exA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let i ← get
  let r ←
    forIn xs (none, 0) fun x b =>
        have __do_jp := fun x_1 =>
          have r := b.snd + x;
          pure (ForInStep.yield (none, r));
        if i < x then pure (ForInStep.done (some x, b.snd)) else __do_jp PUnit.unit
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print exA

noncomputable def exr (xs : List Nat) : ExceptT Nat (StateT S Demonic) Nat := do
  let s ← get
  let mut r := 0
  for x in xs do
    if s.x < x then throw x
    if x < 3 then return x
    r := r + x
  return r
distill_def exrA (xs : List Nat) : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ (exr xs) ⪯[ofStateRepr S.x] exrA 
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [exr]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInTest.exrA : List Nat → StateT Nat Demonic Nat :=
fun xs => do
  let i ← get
  let r ←
    forIn xs (none, 0) fun x b =>
        have __do_jp := fun x_1 =>
          if x < 3 then pure (ForInStep.done (some x, b.snd))
          else
            have r := b.snd + x;
            pure (ForInStep.yield (none, r));
        if i < x then pure (ForInStep.done (some x, b.snd)) else __do_jp PUnit.unit
  match r.fst with
    | some a => pure a
    | none => pure r.snd
-/
#guard_msgs in
#print exrA

noncomputable def unitLoop (xs : Array Nat) : ExceptT Nat (StateT S Demonic) Unit := do
  for x in xs do
    if x < 3 then throw x
    set (S.mk x 0)
distill_def unitLoopA (xs : Array Nat) : ExceptT Nat (StateT Nat Demonic) Unit from
  ⦃fun _ => True⦄ (unitLoop xs) ⪯[ofStateRepr S.x] unitLoopA 
    ⦃fun _ _ _ => True; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [unitLoop]
  invariants
  · fun _ _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.ForInTest.unitLoopA : Array Nat → ExceptT Nat (StateT Nat Demonic) Unit :=
fun xs => do
  forIn xs PUnit.unit fun x a =>
      have __do_jp := fun x_1 => do
        set x
        pure (ForInStep.yield PUnit.unit);
      if x < 3 then throw x else __do_jp PUnit.unit
  pure PUnit.unit
-/
#guard_msgs in
#print unitLoopA

end Distillery.ForInTest
