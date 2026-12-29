import DistilleryTests.Setup.Blocks

/-!
# The patterns of the arguments of a hole

The rule `RefSpec.twice p q` asks for the refinements `c₁ x y ⪯ F (p x y)` and `c₂ x y ⪯ F (q x y)` for
all `x` and `y`, so the run reaches the hole `?F` at the patterns `p x y` and `q x y`.

- Without a key, the first goal determines `?F`: in `pairA`, the goal at `(x, y)` gives
  `?F := fun a => set a.1`, and the second goal meets this program. A term of a proposition is no part of the
  pattern (`proofA`). The type of a variable can mention another variable, as the type of `h` in the pattern
  `⟨x, h⟩` of `guardedA`. A repeated variable (`repeatA`) is no pattern, and the run fails.
- With a key, each pattern gives a clause: in `keysA`, `?F a` tests `a.1 = 1`. The second goal of `keyA` has
  the key of the first one, and meets the program of its clause. The keys of `tupleKeyA` are the pairs `(1, 2)`
  and `(1, 3)`. In `depKeyA`, the key `64` fixes the type of the other component, and the run fails. The pattern `⟨64, 5⟩` of
  `depClosedA` has no variable, and its only clause needs no test.
- In `openA` and `branchA`, the second pattern has no key and determines `?F`. The check of the first goal
  after the run decides the condition `5 = 5` of `branchA`.
- In `joinA`, the value solver recorded a solution for the argument `(5, v + 1)`, so the hole receives a
  variable and tests no key.
- The run finishes a hole before it reads its program. In `bindKeyA` and `bindOpenA`, the program contains the
  continuation of a bind. In `cellsKeyA` and `cellsOpenA`, it contains a hole with the keys `1` and `2`. The
  second goal of `cellsKeyA` meets the finished program `if 2 = 1 then … else …` at the key `2`, for a concrete
  `if` with the condition `y = 5`. The programs of `bindDiffA`
  differ in the continuation, and the run fails. In `branchKeyA`, the concrete program also branches on the
  condition `5 = 5`. In `letA`, the pattern `(y, x)` lists the variables against their order in the context.

Here `set v` stands for `modifyIf (fun _ => True) fun _ => v`. The test pins the module
`Distillery.Tactic.Distill.Holes` and the deviation "synthesis holes in their context" (`D5`) of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.HolePatterns

abbrev W := BitVec 64

@[local distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl
@[local distill_pure] distill_congr abs_pair Prod.mk
@[local distill_pure] distill_congr abs_add (· + · : W → W → W)

def twice (c₁ c₂ : W → W → BlockM CS Unit) (n : W) : BlockM CS Unit := do c₁ n n; c₂ n n

def twiceAt {κ : Type} (p q : W → W → κ) (F : κ → BlockM W Unit) (n : W) : BlockM W Unit := do
  F (p n n); F (q n n)

theorem RefSpec.twice {κ : Type} (p q : W → W → κ) (c₁ c₂ : W → W → BlockM CS Unit) (n : W)
    {F : κ → BlockM W Unit}
    (h₁ : ∀ x y, ⦃fun _ => True⦄ (c₁ x y) ⪯[ofStateRepr view] (F (p x y))
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄)
    (h₂ : ∀ x y, ⦃fun _ => True⦄ (c₂ x y) ⪯[ofStateRepr view] (F (q x y))
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.twice c₁ c₂ n) ⪯[ofStateRepr view] (twiceAt p q F n)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  Refinement.bind (h₁ n n) fun _ _ => h₂ n n

/-! ## Patterns without a key -/

distill_def pairA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun x _ => setC x) n) ⪯[ofStateRepr view] pairA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (fun x y => (x, y)) (fun x y => (x, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.pairA : W → BlockM W Unit :=
fun n => twiceAt Prod.mk Prod.mk (fun a => modifyIf (fun x => True) fun x => a.fst) n
-/
#guard_msgs in
#print pairA

/-- The abstract program is given, and has the projections `(x, y).1` and `(x, y).2`. -/
example (n : W) :
    ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun _ y => setC y) n) ⪯[ofStateRepr view]
      (twiceAt (fun x y => (x, y)) (fun x y => (y, x))
        (fun p => modifyIf (fun _ => True) fun _ => p.1) n)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill [RefSpec.twice] with finish

distill_def proofA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun _ y => setC y) n) ⪯[ofStateRepr view] proofA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (κ := { v : W // v = v }) (fun x _ => ⟨x, rfl⟩) (fun _ y => ⟨y, rfl⟩)] with finish

/--
info: def Distillery.Blocks.HolePatterns.proofA : W → BlockM W Unit :=
fun n => twiceAt (fun x x_1 => ⟨x, ⋯⟩) (fun x y => ⟨y, ⋯⟩) (fun a => modifyIf (fun x => True) fun x => a.val) n
-/
#guard_msgs in
#print proofA

/--
error: No spec applicable to program setC
  x✝ in monad ExceptT Lbl (StateT CS Demonic). Candidates were [SpecProof.global Distillery.Blocks.RefSpec.setC].
-/
#guard_msgs in
distill_def repeatA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun x _ => setC x) n) ⪯[ofStateRepr view] repeatA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (fun x _ => (x, x)) (fun x _ => (x, x))] with finish

def guarded {q : W → Prop} (c : W → BlockM CS Unit) (v : { v : W // q v }) : BlockM CS Unit := c v.1

theorem RefSpec.guarded {q : W → Prop} (c : W → BlockM CS Unit) (v : { v : W // q v })
    {F : { v : W // q v } → BlockM W Unit}
    (h : ∀ x (hx : q x), ⦃fun _ => True⦄ (c x) ⪯[ofStateRepr view] (F ⟨x, hx⟩)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.guarded c v) ⪯[ofStateRepr view] (F v)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := h v.1 v.2

distill_def guardedA (v : { v : W // v ≠ 0 }) : BlockM W Unit from
  ⦃fun _ => True⦄ (guarded setC v) ⪯[ofStateRepr view] guardedA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.guarded] with finish

/--
info: def Distillery.Blocks.HolePatterns.guardedA : { v // v ≠ 0 } → BlockM W Unit :=
fun v => modifyIf (fun x => True) fun x => v.val
-/
#guard_msgs in
#print guardedA

/-! ## Patterns with a key -/

distill_def keyA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun _ y => setC y) n) ⪯[ofStateRepr view] keyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (fun x _ => (1, x)) (fun _ y => (1, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.keyA : W → BlockM W Unit :=
fun n => twiceAt (fun x x_1 => (1, x)) (fun x => Prod.mk 1) (fun a => modifyIf (fun x => True) fun x => a.snd) n
-/
#guard_msgs in
#print keyA

distill_def keysA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x y => do setC x; setC y) (fun x y => do setC x; setC y) n) ⪯[ofStateRepr view] keysA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (fun x y => (1, x, y)) (fun x y => (2, y, x))] with finish

/--
info: def Distillery.Blocks.HolePatterns.keysA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x y => (1, x, y)) (fun x y => (2, y, x))
    (fun a =>
      if a.fst = 1 then do
        modifyIf (fun x => True) fun x => a.snd.fst
        modifyIf (fun x => True) fun x => a.snd.snd
      else do
        modifyIf (fun x => True) fun x => a.snd.snd
        modifyIf (fun x => True) fun x => a.snd.fst)
    n
-/
#guard_msgs in
#print keysA

distill_def tupleKeyA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun _ _ => setC 7) n) ⪯[ofStateRepr view] tupleKeyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (fun x _ => ((1, 2), x)) (fun x _ => ((1, 3), x))] with finish

/--
info: def Distillery.Blocks.HolePatterns.tupleKeyA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => ((1, 2), x)) (fun x x_1 => ((1, 3), x))
    (fun a =>
      if a.fst.fst = 1 ∧ a.fst.snd = 2 then modifyIf (fun x => True) fun x => a.snd
      else modifyIf (fun x => True) fun x => 7)
    n
-/
#guard_msgs in
#print tupleKeyA

/--
error: No spec applicable to program setC
  x✝ in monad ExceptT Lbl (StateT CS Demonic). Candidates were [SpecProof.global Distillery.Blocks.RefSpec.setC].
-/
#guard_msgs in
distill_def depKeyA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun _ y => setC y) n) ⪯[ofStateRepr view] depKeyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (κ := (k : Nat) × BitVec k) (fun x _ => ⟨64, x⟩) (fun _ y => ⟨64, y⟩)] with finish

distill_def depClosedA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ _ => setC 3) (fun _ _ => setC 3) n) ⪯[ofStateRepr view] depClosedA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (κ := (k : Nat) × BitVec k) (fun _ _ => ⟨64, 5⟩) (fun _ _ => ⟨64, 5⟩)] with finish

/--
info: def Distillery.Blocks.HolePatterns.depClosedA : W → BlockM W Unit :=
fun n => twiceAt (fun x x_1 => ⟨64, 5⟩) (fun x x_1 => ⟨64, 5⟩) (fun a => modifyIf (fun x => True) fun x => 3) n
-/
#guard_msgs in
#print depClosedA

/-! ## A pattern without a key after a pattern with a key -/

distill_def openA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ y => setC y) (fun _ y => setC y) n) ⪯[ofStateRepr view] openA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (fun _ y => (1, y)) (fun x y => (x, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.openA : W → BlockM W Unit :=
fun n => twiceAt (fun x => Prod.mk 1) Prod.mk (fun a => modifyIf (fun x => True) fun x => a.snd) n
-/
#guard_msgs in
#print openA

noncomputable def branch (x : W) : BlockM CS Unit := if x = 5 then setC 1 else setC 2

distill_def branchA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ _ => branch 5) (fun x _ => branch x) n) ⪯[ofStateRepr view] branchA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [branch, RefSpec.twice (fun _ _ => 5) (fun x _ => x)] with finish

/--
info: def Distillery.Blocks.HolePatterns.branchA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => 5) (fun x x_1 => x)
    (fun x => if x = 5 then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2) n
-/
#guard_msgs in
#print branchA

/-! ## Arguments with a recorded solution -/

@[local distill high] theorem RefSpec.setW (v v' : W) {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => PureRefinement v v' True Eq ∧ Q () () ⟨v, s.zf⟩⦄
      (setC v) ⪯[ofStateRepr view] (modifyIf (fun _ => True) fun _ => v' : BlockM W Unit) ⦃Q; E⦄ :=
  ⟨fun s h => by
    obtain rfl : v = v' := h.1.rel
    exact (Blocks.RefSpec.setC (Q := Q) (E := E) v).le_wrp s h.2⟩

noncomputable def joinP (b : Bool) (v : W) : BlockM CS Unit := do
  let p ← if b then pure ((5 : W), v + 1) else pure (6, v)
  setC p.2

distill_def joinA (b : Bool) (v : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (joinP b v) ⪯[ofStateRepr view] joinA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [joinP] with finish

/--
info: def Distillery.Blocks.HolePatterns.joinA : Bool → W → BlockM W Unit :=
fun b v =>
  have __do_jp := fun x => modifyIf (fun x => True) fun x_1 => x.snd;
  if b = true then do
    let y ← pure (5, v + 1)
    __do_jp y
  else do
    let y ← pure (6, v)
    __do_jp y
-/
#guard_msgs in
#print joinA

/-! ## Programs with a continuation, a waiting hole or a binding -/

noncomputable def bindP (v : W) : BlockM CS Unit := do decC; setC v

distill_def bindKeyA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => bindP x) (fun _ y => bindP y) n) ⪯[ofStateRepr view] bindKeyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [bindP, RefSpec.twice (fun x _ => (1, x)) (fun _ y => (1, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.bindKeyA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => (1, x)) (fun x => Prod.mk 1)
    (fun a => do
      let _ ←
        do
          let z ← peek fun a => a - 1 == 0
          modifyIf (fun x => True) fun x => x - 1
          pure z
      modifyIf (fun x => True) fun x => a.snd)
    n
-/
#guard_msgs in
#print bindKeyA

distill_def bindOpenA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ y => bindP y) (fun _ y => bindP y) n) ⪯[ofStateRepr view] bindOpenA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [bindP, RefSpec.twice (fun _ y => (5, y)) (fun x y => (x, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.bindOpenA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x => Prod.mk 5) Prod.mk
    (fun a => do
      let _ ←
        do
          let z ← peek fun a => a - 1 == 0
          modifyIf (fun x => True) fun x => x - 1
          pure z
      modifyIf (fun x => True) fun x => a.snd)
    n
-/
#guard_msgs in
#print bindOpenA

/--
error: No spec applicable to the program at the key [5] of a postponed hole: the abstract program does not match. Candidates were [SpecProof.global Distillery.Blocks.HolePatterns.bindP.eq_1,
 SpecProof.global Distillery.Blocks.HolePatterns.bindP.eq_def].
The program:
  bindP 3
The abstract program of the hole at the key:
  do
    let _ ←
      do
        let z ← peek fun a => a - 1 == 0
        modifyIf (fun x => True) fun x => x - 1
        pure z
    modifyIf (fun x => True) fun x => 4
The abstract program that the goal at the key synthesizes:
  do
    let _ ←
      do
        let z ← peek fun a => a - 1 == 0
        modifyIf (fun x => True) fun x => x - 1
        pure z
    modifyIf (fun x => True) fun x => 3
-/
#guard_msgs in
distill_def bindDiffA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ _ => bindP 3) (fun _ _ => bindP 4) n) ⪯[ofStateRepr view] bindDiffA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [bindP, RefSpec.twice (fun _ _ => 5) (fun x _ => x)] with finish

noncomputable def cellsP (v : W) : BlockM CS Unit := cells [((1 : W), setC v), (2, branch v)]

distill_def cellsKeyA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => cellsP x) (fun _ y => cellsP y) n) ⪯[ofStateRepr view] cellsKeyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [cellsP, branch, RefSpec.cells (I := fun _ => True), RefSpec.twice (fun x _ => (1, x)) (fun _ y => (1, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.cellsKeyA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => (1, x)) (fun x => Prod.mk 1)
    (fun a =>
      cellsAt
        (fun a_1 =>
          if a_1 = 1 then modifyIf (fun x => True) fun x => a.snd
          else if a.snd = 5 then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2)
        (List.map Prod.fst [(1, setC a.snd), (2, branch a.snd)]))
    n
-/
#guard_msgs in
#print cellsKeyA

distill_def cellsOpenA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ y => cellsP y) (fun _ y => cellsP y) n) ⪯[ofStateRepr view] cellsOpenA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [cellsP, branch, RefSpec.cells (I := fun _ => True), RefSpec.twice (fun _ y => (5, y)) (fun x y => (x, y))] with finish

/--
info: def Distillery.Blocks.HolePatterns.cellsOpenA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x => Prod.mk 5) Prod.mk
    (fun a =>
      cellsAt
        (fun a_1 =>
          if a_1 = 1 then modifyIf (fun x => True) fun x => a.snd
          else if a.snd = 5 then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2)
        (List.map Prod.fst [(1, setC a.snd), (2, branch a.snd)]))
    n
-/
#guard_msgs in
#print cellsOpenA

distill_def branchKeyA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => branch x) (fun _ _ => branch 5) n) ⪯[ofStateRepr view] branchKeyA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [branch, RefSpec.twice (fun x _ => x) (fun _ _ => 5)] with finish

/--
info: def Distillery.Blocks.HolePatterns.branchKeyA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => x) (fun x x_1 => 5)
    (fun x => if x = 5 then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2) n
-/
#guard_msgs in
#print branchKeyA

noncomputable def letP (x y : W) : BlockM CS Unit := do
  let a := x + y
  setC a
  setC a

distill_def letA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice letP letP n) ⪯[ofStateRepr view] letA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [letP, RefSpec.twice (fun x y => (y, x)) (fun x y => (y, x))] with finish

/--
info: def Distillery.Blocks.HolePatterns.letA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x y => (y, x)) (fun x y => (y, x))
    (fun a =>
      have a := a.snd + a.fst;
      do
      modifyIf (fun x => True) fun x => a
      modifyIf (fun x => True) fun x => a)
    n
-/
#guard_msgs in
#print letA

end Distillery.Blocks.HolePatterns
