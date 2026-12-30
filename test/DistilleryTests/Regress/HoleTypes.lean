import DistilleryTests.Regress.HolePatterns
import DistilleryTests.Regress.Split

/-!
# The types of the parts of a hole's arguments

A pattern splits the arguments of a hole `?F` into variables and keys, and the program `?G (r xs)` of
a clause reads the variables from the arguments. The type of a part can depend on another part, and
the type of `?F` can mention a variable of the context.

- In `depPairA`, the pattern `⟨64, x, y⟩ : (k : Nat) × BitVec k × BitVec k` fixes the type `BitVec 64` of the
  variables by a key. The read of `x` has the type `BitVec a.1`, so no program `?F` exists, and the run fails.
- The keys `⟨64, 5⟩` and `⟨32, 5⟩` of `depKeysA` have second components of the types `BitVec 64` and `BitVec 32`.
  The test compares them by `HEq`, and the first component decides it. In `depArgsA`, the parts are two arguments.
- The type of the hole in `outerA` and `outerKeyA` is `Nat × Nat → SM (BitVec n) Unit`. It mentions
  the variable `n`, so `n` is a constant for the hole, and a program that abstracts `n` is ill-typed.
- In `sizeA`, the argument `(b, w)` has the type `BitVec w × Nat`, and the value solver recorded a solution
  for it.
- In `nestedA`, the types of the variables `x` and `y` mention the variable `w` of the same pattern.
- In `proofArgA`, the proof in the pattern is `h.1`, which the pattern leaves out, and the type of `y` mentions
  this proof. The run fails.

The test pins `mkClause?` of the module `Distillery.Tactic.Distill.Holes`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.HolePatterns

attribute [local distill_pure low] PureRefinement.refl
attribute [local distill_pure] abs_pair abs_add

/--
error: No spec applicable to program setC
  x✝ in monad ExceptT Lbl (StateT CS Demonic). Candidates were [SpecProof.global Distillery.Blocks.RefSpec.setC].
-/
#guard_msgs in
distill_def depPairA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => setC x) (fun x _ => setC x) n) ⪯[ofStateRepr view] depPairA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (κ := (k : Nat) × BitVec k × BitVec k) (fun x y => ⟨64, x, y⟩) (fun x y => ⟨64, x, y⟩)] with finish

#guard_msgs in
distill_def depKeysA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ _ => setC 3) (fun _ _ => setC 4) n) ⪯[ofStateRepr view] depKeysA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.twice (κ := (k : Nat) × BitVec k) (fun _ _ => ⟨64, 5⟩) (fun _ _ => ⟨32, 5⟩)] with finish

/--
info: def Distillery.Blocks.HolePatterns.depKeysA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => ⟨64, 5⟩) (fun x x_1 => ⟨32, 5⟩)
    (fun a =>
      if a.fst = 64 ∧ a.snd ≍ 5 then modifyIf (fun x => True) fun x => 3 else modifyIf (fun x => True) fun x => 4)
    n
-/
#guard_msgs in
#print depKeysA

def two (c₁ c₂ : BlockM CS Unit) : BlockM CS Unit := do c₁; c₂
def twoA (c₁ c₂ : BlockM W Unit) : BlockM W Unit := do c₁; c₂

theorem RefSpec.two {κ : Type} {τ : κ → Type} (k₁ k₂ : κ) (t₁ : τ k₁) (t₂ : τ k₂) (c₁ c₂ : BlockM CS Unit)
    {F : (k : κ) → τ k → BlockM W Unit}
    (h₁ : ⦃fun _ => True⦄ c₁ ⪯[ofStateRepr view] (F k₁ t₁)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄)
    (h₂ : ⦃fun _ => True⦄ c₂ ⪯[ofStateRepr view] (F k₂ t₂)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.two c₁ c₂) ⪯[ofStateRepr view] (twoA (F k₁ t₁) (F k₂ t₂))
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  Refinement.bind h₁ fun _ _ => h₂

#guard_msgs in
distill_def depArgsA : BlockM W Unit from
  ⦃fun _ => True⦄ (two (setC 3) (setC 4)) ⪯[ofStateRepr view] depArgsA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.two (τ := BitVec) 64 32 5 5] with finish

/--
info: def Distillery.Blocks.HolePatterns.depArgsA : BlockM W Unit :=
twoA (if 64 = 64 ∧ 5 ≍ 5 then modifyIf (fun x => True) fun x => 3 else modifyIf (fun x => True) fun x => 4)
  (if 32 = 64 ∧ 5 ≍ 5 then modifyIf (fun x => True) fun x => 3 else modifyIf (fun x => True) fun x => 4)
-/
#guard_msgs in
#print depArgsA

open SplitTest in
def one {κ : Type} {n : Nat} (_ : κ) (c : SM (BitVec n) Unit) :
    SM (BitVec n) Unit := c
open SplitTest in
def oneAt {κ : Type} {n : Nat} (p : κ) (F : κ → SM (BitVec n) Unit) :
    SM (BitVec n) Unit := F p

open SplitTest in
theorem RefSpec.one {κ : Type} {n : Nat} (p : κ) (c : SM (BitVec n) Unit)
    {F : κ → SM (BitVec n) Unit}
    (h : ⦃fun _ => True⦄ c ⪯[γ (BitVec n)] (F p) ⦃fun _ _ _ => True⦄) :
    ⦃fun _ => True⦄ (one p c) ⪯[γ (BitVec n)] (oneAt p F) ⦃fun _ _ _ => True⦄ := h

open SplitTest in
#guard_msgs in
distill_def outerA (n m : Nat) : SM (BitVec n) Unit from
  ⦃fun _ => True⦄ (one (n, m) (set (0 : BitVec n))) ⪯[γ (BitVec n)] outerA ⦃fun _ _ _ => True⦄
  using [RefSpec.one]

/--
info: def Distillery.Blocks.HolePatterns.outerA : (n : Nat) → Nat → SplitTest.SM (BitVec n) Unit :=
fun n m => oneAt (n, m) fun a => set 0
-/
#guard_msgs in
#print outerA

open SplitTest in
#guard_msgs in
distill_def outerKeyA (n : Nat) : SM (BitVec n) Unit from
  ⦃fun _ => True⦄ (one (n, 1) (set (0 : BitVec n))) ⪯[γ (BitVec n)] outerKeyA ⦃fun _ _ _ => True⦄
  using [RefSpec.one]

/--
info: def Distillery.Blocks.HolePatterns.outerKeyA : (n : Nat) → SplitTest.SM (BitVec n) Unit :=
fun n => oneAt (n, 1) fun a => set 0
-/
#guard_msgs in
#print outerKeyA

@[local distill_pure] distill_congr abs_ofNat (BitVec.ofNat 64 ·)
attribute [local distill high] RefSpec.setW

noncomputable def sizeP {w : Nat} (b : BitVec w) : BlockM CS Unit := do
  let p ← pure (b, w)
  setC (BitVec.ofNat 64 p.2)

#guard_msgs in
distill_def sizeA {w : Nat} (b : BitVec w) : BlockM W Unit from
  ⦃fun _ => True⦄ (sizeP b) ⪯[ofStateRepr view] sizeA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [sizeP] with finish

/--
info: def Distillery.Blocks.HolePatterns.sizeA : {w : Nat} → BitVec w → BlockM W Unit :=
fun {w} b => do
  let y ← pure (b, w)
  modifyIf (fun x => True) fun x => BitVec.ofNat 64 y.snd
-/
#guard_msgs in
#print sizeA

def sized (c : (w : Nat) → BitVec w → BitVec w → BlockM CS Unit) (p : (w : Nat) × BitVec w × BitVec w) :
    BlockM CS Unit := c p.1 p.2.1 p.2.2

theorem RefSpec.sized (c : (w : Nat) → BitVec w → BitVec w → BlockM CS Unit)
    (p : (w : Nat) × BitVec w × BitVec w) {F : (w : Nat) × BitVec w × BitVec w → BlockM W Unit}
    (h : ∀ w x y, ⦃fun _ => True⦄ (c w x y) ⪯[ofStateRepr view] (F ⟨w, x, y⟩)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.sized c p) ⪯[ofStateRepr view] (F p)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := h p.1 p.2.1 p.2.2

@[local distill_pure] theorem abs_setWidth {w : Nat} {x x' : BitVec w} (h : PureRefinement x x' True Eq) :
    PureRefinement (x.setWidth 64) (x'.setWidth 64) True Eq := fun ht => by rw [h ht]

#guard_msgs in
distill_def nestedA (p : (w : Nat) × BitVec w × BitVec w) : BlockM W Unit from
  ⦃fun _ => True⦄ (sized (fun _ x y => do setC (x.setWidth 64); setC (y.setWidth 64)) p) ⪯[ofStateRepr view] nestedA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.sized] with finish

/--
info: def Distillery.Blocks.HolePatterns.nestedA : (w : Nat) × BitVec w × BitVec w → BlockM W Unit :=
fun p => do
  modifyIf (fun x => True) fun x => BitVec.setWidth 64 p.snd.fst
  modifyIf (fun x => True) fun x => BitVec.setWidth 64 p.snd.snd
-/
#guard_msgs in
#print nestedA

structure Dep where
  a : W
  h : a ≠ 0
  v : { v : W // h = h ∧ v ≠ 1 }

theorem RefSpec.dep (r : Dep) (hr : r.a ≠ 0 ∧ True) (c : W → BlockM CS Unit) {F : Dep → BlockM W Unit}
    (H : ∀ (x : W) (h : x ≠ 0 ∧ True) (y : { v : W // h.1 = h.1 ∧ v ≠ 1 }),
      ⦃fun _ => True⦄ (c y.1) ⪯[ofStateRepr view] (F ⟨x, h.1, y⟩)
        ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.guarded c r.v) ⪯[ofStateRepr view] (F r)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := H r.a hr r.v

/--
error: No spec applicable to program setC
  y✝.val in monad ExceptT Lbl
  (StateT CS
    Demonic). Candidates were [SpecProof.global Distillery.Blocks.HolePatterns.RefSpec.setW,
 SpecProof.global Distillery.Blocks.RefSpec.setC].
-/
#guard_msgs in
distill_def proofArgA (r : Dep) : BlockM W Unit from
  ⦃fun _ => True⦄ (guarded (fun y => setC y) r.v) ⪯[ofStateRepr view] proofArgA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.dep r ⟨r.h, trivial⟩] with finish

end Distillery.Blocks.HolePatterns
