import DistilleryTests.Regress.Split

/-!
# A join point becomes an abstract join point

The program `steps` updates a mutable variable `x` in both branches of three consecutive `if`s,
and the do-elaborator shares the code after each `if` through a join point `__do_jp`. The run gives
the abstract program one join point for each concrete join point. Each jump `__do_jp () x` becomes
the jump `__do_jp () x'` to the abstract join point, where `x'` is the abstract value of the
argument `x`, and the run distills the code of each join point once: the abstract program has one
`set` and six jumps, where the inlined join points give eight `set`s.

The program `wide` jumps to its join point after `pick x`, which returns one of three values. The
continuation of `pick x` is the postcondition of the split of `pick x`, and the run weakens it to a
hypothesis `?H r r' s` that each of the three results establishes. So the run proves the
continuation once, for a result `r` with the abstract value `r'`, and the abstract program has one
jump after `pick x`.

The run eta-reduces the join point `fun x => store x` of `constP` to the constant `store`, and the
join point `fun x => storeAt v x` of `partialP` to `storeAt v`. The program `chainP` has three `if`s
with such join points, and its abstract program has one copy of `store`. The join point of `zeroP`
has no parameter. The type `Cont` of the join point of `contP` hides its parameter, so the run
substitutes the join point. The test pins the deviation "synthesis holes" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery SplitTest

namespace JoinPointTest


@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

def steps (v : Nat) : SM Nat Unit := do
  let s ← get
  let mut x := s
  if 0 < x then x := x + v else x := x - v
  if 1 < x then x := x + v else x := x - v
  if 2 < x then x := x + v else x := x - v
  set x

distill_def stepsA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (steps v) ⪯[γ Nat] stepsA ⦃fun _ _ _ => True⦄
  using [steps]

/--
info: def JoinPointTest.stepsA : Nat → SM Nat Unit :=
fun v => do
  let x ← get
  have __do_jp : PUnit → Nat → StateT Nat Demonic PUnit := fun x x_1 =>
    have __do_jp := fun x x_2 =>
      have __do_jp := fun x x_3 => set x_3;
      if 2 < x_2 then
        have x := x_2 + v;
        __do_jp PUnit.unit x
      else
        have x := x_2 - v;
        __do_jp PUnit.unit x;
    if 1 < x_1 then
      have x := x_1 + v;
      __do_jp PUnit.unit x
    else
      have x := x_1 - v;
      __do_jp PUnit.unit x
  if 0 < x then
      have x := x + v;
      __do_jp PUnit.unit x
    else
      have x := x - v;
      __do_jp PUnit.unit x
-/
#guard_msgs in
#print stepsA

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)

def pick (x : Nat) : SM Nat Nat := if x = 0 then pure (x + 2) else if x = 1 then pure 3 else pure 1

def wide : SM Nat Nat := do
  let x ← get
  let mut y := 0
  if x < 2 then y ← pick x
  return y + 1

distill_def wideA : SM Nat Nat from
  ⦃fun _ => True⦄ wide ⪯[γ Nat] wideA ⦃fun _ _ _ => True⦄
  using [wide, pick]

/--
info: def JoinPointTest.wideA : SM Nat Nat :=
do
  let x ← get
  have __do_jp : PUnit → Nat → StateT Nat Demonic Nat := fun x x_1 => pure (x_1 + 1)
  if x < 2 then do
      let s ← if x = 0 then pure (x + 2) else if x = 1 then pure 3 else pure 1
      __do_jp PUnit.unit s
    else __do_jp PUnit.unit 0
-/
#guard_msgs in
#print wideA

def store (x : Nat) : SM Nat Unit := do set x; set (x + 1)

def constP (v : Nat) : SM Nat Unit := do
  let s ← get
  let x ← if 0 < s then pure (s + v) else pure v
  store x

distill_def constA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (constP v) ⪯[γ Nat] constA ⦃fun _ _ _ => True⦄
  using [constP, store]

/--
info: def JoinPointTest.constA : Nat → SM Nat Unit :=
fun v => do
  let x ← get
  have __do_jp : Nat → StateT Nat Demonic PUnit := fun x => do
    set x
    set (x + 1)
  if 0 < x then do
      let _ ← pure (x + v)
      __do_jp (x + v)
    else do
      let v ← pure v
      __do_jp v
-/
#guard_msgs in
#print constA

def storeAt (v x : Nat) : SM Nat Unit := do set x; set (x + v)

def partialP (v : Nat) : SM Nat Unit := do
  let s ← get
  let x ← if 0 < s then pure (s + v) else pure v
  storeAt v x

distill_def partialA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (partialP v) ⪯[γ Nat] partialA ⦃fun _ _ _ => True⦄
  using [partialP, storeAt]

/--
info: def JoinPointTest.partialA : Nat → SM Nat Unit :=
fun v => do
  let x ← get
  have __do_jp : Nat → StateT Nat Demonic PUnit := fun x => do
    set x
    set (x + v)
  if 0 < x then do
      let _ ← pure (x + v)
      __do_jp (x + v)
    else do
      let v ← pure v
      __do_jp v
-/
#guard_msgs in
#print partialA

def step₃ (v x : Nat) : SM Nat Unit := do
  let x ← if 3 < x then pure (x + v) else pure v
  store x

def step₂ (v x : Nat) : SM Nat Unit := do
  let x ← if 2 < x then pure (x + v) else pure v
  step₃ v x

def chainP (v : Nat) : SM Nat Unit := do
  let s ← get
  let x ← if 1 < s then pure (s + v) else pure v
  step₂ v x

distill_def chainA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (chainP v) ⪯[γ Nat] chainA ⦃fun _ _ _ => True⦄
  using [chainP, step₂, step₃, store]

/--
info: def JoinPointTest.chainA : Nat → SM Nat Unit :=
fun v => do
  let x ← get
  have __do_jp : Nat → StateT Nat Demonic PUnit := fun x =>
    have __do_jp := fun x =>
      have __do_jp := fun x => do
        set x
        set (x + 1);
      if 3 < x then do
        let _ ← pure (x + v)
        __do_jp (x + v)
      else do
        let v ← pure v
        __do_jp v;
    if 2 < x then do
      let _ ← pure (x + v)
      __do_jp (x + v)
    else do
      let v ← pure v
      __do_jp v
  if 1 < x then do
      let _ ← pure (x + v)
      __do_jp (x + v)
    else do
      let v ← pure v
      __do_jp v
-/
#guard_msgs in
#print chainA

def zeroP (v : Nat) : SM Nat Unit := do
  let s ← get
  have __do_jp : SM Nat Unit := store v
  if 0 < s then __do_jp else __do_jp

distill_def zeroA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (zeroP v) ⪯[γ Nat] zeroA ⦃fun _ _ _ => True⦄
  using [zeroP, store]

/--
info: def JoinPointTest.zeroA : Nat → SM Nat Unit :=
fun v => do
  let x ← get
  have __do_jp : StateT Nat Demonic PUnit := do
    set v
    set (v + 1)
  if 0 < x then __do_jp else __do_jp
-/
#guard_msgs in
#print zeroA

def Cont := Nat → SM Nat Unit

def contP (v : Nat) : SM Nat Unit :=
  have __do_jp : Cont := fun x => store x
  if 0 < v then __do_jp v else __do_jp 1

distill_def contA (v : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (contP v) ⪯[γ Nat] contA ⦃fun _ _ _ => True⦄
  using [contP, store]

/--
info: def JoinPointTest.contA : Nat → SM Nat Unit :=
fun v =>
  if 0 < v then do
    set v
    set (v + 1)
  else do
    set 1
    set 2
-/
#guard_msgs in
#print contA

end JoinPointTest
