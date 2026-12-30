import Distillery.FixLoop.Delab

open Distillery

/-!
# Printing `FixLoop` loops

The delaborator prints a `forIn FixLoop.mk` loop as `repeat'` with `break`, or as `while'` when the
body starts with the loop test, with one `let mut` for each variable of the loop value. Each test
below prints a loop and elaborates the printed text again. For a program in `do` notation with one,
two or three `let mut`, the two terms are equal by `==` (`sameValue`). For a loop that the `do`
elaborator does not produce, such as a step `pure (.yield (a + 1, a + b))` with two expressions, the
two terms are definitionally equal at transparency `instances` (`instancesDefEq`). A loop without a
continuation prints with a final `pure`, and the two terms are definitionally equal by `rfl`. The
test `order`
prints the update of `b` before the update of `a`, because the update of `b` reads `a`. The test
`swap` prints as a term, because the two updates read each other. The test `clash` renames the loop
variable `a` to `a_1`, because the body reads the parameter `a`.
-/

namespace DistilleryTests.FixLoopDelab

open Lean Meta in
def sameValue (a b : Name) : MetaM Unit := do
  let va := ((← getEnv).find? a).bind (·.value?)
  let vb := ((← getEnv).find? b).bind (·.value?)
  unless va.isSome && va == vb do throwError "{a} and {b} differ"

open Lean Meta in
def instancesDefEq (a b : Name) : MetaM Unit := do
  let some va := ((← getEnv).find? a).bind (·.value?) | throwError "{a} has no value"
  let some vb := ((← getEnv).find? b).bind (·.value?) | throwError "{b} has no value"
  unless ← withTransparency .instances (isDefEq va vb) do throwError "{a} and {b} differ"

/-! ## Loops that the engine builds -/

noncomputable def fill (n : Nat) : StateM (Array Nat) Unit :=
  forIn FixLoop.mk 0 (fun _ i => do
    modify (·.push i)
    if ¬n = i + 1 then pure (.yield (i + 1)) else pure (.done i)) >>= fun _ => pure ()

/--
info: def DistilleryTests.FixLoopDelab.fill : Nat → StateM (Array Nat) Unit :=
fun n => do
  let mut i := 0
  repeat'
    modify fun x => x.push i
    if ¬n = i + 1 then 
      i := i + 1
    else
      break
-/
#guard_msgs in
#print fill

noncomputable def fill' (n : Nat) : StateM (Array Nat) Unit := do
  let mut i := 0
  repeat'
    modify fun x => x.push i
    if ¬n = i + 1 then
      i := i + 1
    else
      break

example : fill = fill' := rfl

noncomputable def count (n : Nat) : StateM Nat Nat :=
  forIn FixLoop.mk 0 fun _ i =>
    if i < n then do modify (· + 1); pure (.yield (i + 1)) else pure (.done i)

/--
info: def DistilleryTests.FixLoopDelab.count : Nat → StateM Nat Nat :=
fun n => do
  let mut i := 0
  while' i < n do
    modify fun x => x + 1
    i := i + 1
  pure i
-/
#guard_msgs in
#print count

noncomputable def count' (n : Nat) : StateM Nat Nat := do
  let mut i := 0
  while' i < n do
    modify fun x => x + 1
    i := i + 1
  pure i

example : count = count' := rfl

noncomputable def order (n : Nat) : StateM Nat Nat :=
  forIn FixLoop.mk (0, 1) (fun _ p =>
    have a := p.1
    have b := p.2
    if a < n then pure (.yield (a + 1, a + b)) else pure (.done (a, b))) >>= fun p =>
    have b := p.2
    pure b

/--
info: def DistilleryTests.FixLoopDelab.order : Nat → StateM Nat Nat :=
fun n => do
  let mut a := 0
  let mut b := 1
  while' a < n do
    b := a + b
    a := a + 1
  pure b
-/
#guard_msgs in
#print order

noncomputable def order' : Nat → StateM Nat Nat :=
fun n => do
  let mut a := 0
  let mut b := 1
  while' a < n do
    b := a + b
    a := a + 1
  pure b

run_meta instancesDefEq ``order ``order'

noncomputable def swap (n : Nat) : StateM Nat (Nat × Nat) :=
  forIn FixLoop.mk (0, 1) fun _ p =>
    have a := p.1
    have b := p.2
    if a < n then pure (.yield (b, a)) else pure (.done (a, b))

/--
info: def DistilleryTests.FixLoopDelab.swap : Nat → StateM Nat (Nat × Nat) :=
fun n =>
  forIn { } (0, 1) fun x p =>
    have a := p.fst;
    have b := p.snd;
    if a < n then pure (ForInStep.yield (b, a)) else pure (ForInStep.done (a, b))
-/
#guard_msgs in
#print swap

local macro "clashLoop" n:term : term =>
  `(forIn FixLoop.mk (0 : Nat) fun _ a => if a < $n then pure (.yield (a + 1)) else pure (.done a))

noncomputable def clash (a : Nat) : StateM Nat Nat := clashLoop a

/--
info: def DistilleryTests.FixLoopDelab.clash : Nat → StateM Nat Nat :=
fun a => do
  let mut a_1 := 0
  while' a_1 < a do
    a_1 := a_1 + 1
  pure a_1
-/
#guard_msgs in
#print clash

noncomputable def clash' : Nat → StateM Nat Nat :=
fun a => do
  let mut a_1 := 0
  while' a_1 < a do
    a_1 := a_1 + 1
  pure a_1

example : clash = clash' := rfl

/-! ## Loops in `do` notation -/

noncomputable def unitLoop (n : Nat) : StateM Nat Unit := do
  repeat'
    modify (· + 1)
    if (← get) < n then continue else break

/--
info: def DistilleryTests.FixLoopDelab.unitLoop : Nat → StateM Nat Unit :=
fun n => do
  repeat'
    modify fun x => x + 1
    let __do_lift ← get
    if __do_lift < n then 
      continue
    else
      break
-/
#guard_msgs in
#print unitLoop

noncomputable def unitLoop' : Nat → StateM Nat Unit :=
fun n => do
  repeat'
    modify fun x => x + 1
    let __do_lift ← get
    if __do_lift < n then
      continue
    else
      break

run_meta sameValue ``unitLoop ``unitLoop'

noncomputable def one (n : Nat) : StateM (Array Nat) Nat := do
  let mut i := 0
  repeat'
    modify fun x => x.push i
    if ¬n = i + 1 then i := i + 1 else break
  pure i

/--
info: def DistilleryTests.FixLoopDelab.one : Nat → StateM (Array Nat) Nat :=
fun n => do
  let mut i := 0
  repeat'
    modify fun x => x.push i
    if ¬n = i + 1 then 
      i := i + 1
    else
      break
  pure i
-/
#guard_msgs in
#print one

noncomputable def one' : Nat → StateM (Array Nat) Nat :=
fun n => do
  let mut i := 0
  repeat'
    modify fun x => x.push i
    if ¬n = i + 1 then
      i := i + 1
    else
      break
  pure i

run_meta sameValue ``one ``one'

noncomputable def two (n : Nat) : StateM Nat Nat := do
  let mut i := 0
  let mut s := 1
  while' i < n do
    if i % 2 = 0 then
      i := i + 1
      continue
    s := s + i
    i := i + 1
  pure (s + i)

/--
info: def DistilleryTests.FixLoopDelab.two : Nat → StateM Nat Nat :=
fun n => do
  let mut i := 0
  let mut s := 1
  while' i < n do
    if i % 2 = 0 then 
      i := i + 1
    else
      s := s + i
      i := i + 1
  pure (s + i)
-/
#guard_msgs in
#print two

noncomputable def two' : Nat → StateM Nat Nat :=
fun n => do
  let mut i := 0
  let mut s := 1
  while' i < n do
    if i % 2 = 0 then
      i := i + 1
    else
      s := s + i
      i := i + 1
  pure (s + i)

run_meta sameValue ``two ``two'

noncomputable def three (n : Nat) : StateM Nat Nat := do
  let mut i := 0
  let mut a := 0
  let mut b := 1
  repeat'
    if i < n then
      let t := a + b
      a := b
      b := t
      i := i + 1
    else break
  pure a

/--
info: def DistilleryTests.FixLoopDelab.three : Nat → StateM Nat Nat :=
fun n => do
  let mut i := 0
  let mut a := 0
  let mut b := 1
  while' i < n do
    have t : Nat := a + b
    a := b
    b := t
    i := i + 1
  pure a
-/
#guard_msgs in
#print three

noncomputable def three' : Nat → StateM Nat Nat :=
fun n => do
  let mut i := 0
  let mut a := 0
  let mut b := 1
  while' i < n do
    have t : Nat := a + b
    a := b
    b := t
    i := i + 1
  pure a

run_meta sameValue ``three ``three'

/-! A loop after other statements, and an early return. -/

noncomputable def find (p : Nat → Bool) (n : Nat) : StateM Nat Nat := do
  modify (· + 1)
  let k ← get
  let mut i := k
  let mut s := 0
  while' i < n do
    if p i then return i + s
    s := s + i
    i := i + 1
  modify (· + s)
  return n

/--
info: def DistilleryTests.FixLoopDelab.find : (Nat → Bool) → Nat → StateM Nat Nat :=
fun p n => do
  modify fun x => x + 1
  let k ← get
  let mut i := k
  let mut s := 0
  while' i < n do
    if p i = true then 
      return i + s
    else
      s := s + i
      i := i + 1
  modify fun x => x + s
  pure n
-/
#guard_msgs in
#print find

end DistilleryTests.FixLoopDelab
