import DistilleryTests.Regress.HolePatterns

/-!
# The abstract program of a hole or of the statement in the other steps

- A given abstract program and a spec can state the same projection of a constructor: `fooA (x, y).1` in the
  first example. In the second one, only the unification of the projections determines the variable `x` of the
  spec. The run reduces a projection of a given program only if no spec takes the program.
- The second goal of `matchA` meets the finished program `if 2 = 1 then … else match …` at the key `2`, and
  the concrete program is a `match`. In `condA`, it is a `cond`. In `diteA`, the finished program is an `if` with a
  hypothesis, and the concrete program is the one of its first branch.
- In `stopA`, the goal at the key `5` stops without a spec. The second goal determines `?F`, so the emitted
  condition is `stopP 5 ⪯ set 5`. The programs of `stopDiffA` differ before the stop, and the run fails.
- In `leakA`, the first goal puts a variable of the run into the program. The second goal reads this program, and
  the run fails.

The test pins `wpSimpAbs?`, `wpHole?` and `closeWaitingHoles` of the module `Distillery.Tactic.Distill.Holes`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.HolePatterns

attribute [local distill_pure low] PureRefinement.refl
attribute [local distill_pure] abs_pair abs_add

opaque foo : BlockM CS Unit
opaque fooA : W → BlockM W Unit

example (x y : W)
    (h : ⦃fun _ => True⦄ foo ⪯[ofStateRepr view] (fooA (x, y).1)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ foo ⪯[ofStateRepr view] (fooA (x, y).1)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill [h] with finish

example (x y : W)
    (h : ∀ x y : W, ⦃fun _ => True⦄ foo ⪯[ofStateRepr view] (fooA (x, y).2)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (do foo; setC x) ⪯[ofStateRepr view]
      (do fooA (x, y).2; modifyIf (fun _ => True) fun _ => x)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill [h] with finish

noncomputable def byMatch (o : Option W) : BlockM CS Unit := match o with | none => setC 4 | some y => setC y
noncomputable def byCond (b : Bool) : BlockM CS Unit := cond b (setC 1) (setC 2)
noncomputable def byDite (x : W) : BlockM CS Unit := if _h : x = 5 then setC 1 else setC x

def twiceOn {α : Type} (c₁ c₂ : α → BlockM CS Unit) (n : α) : BlockM CS Unit := do c₁ n; c₂ n
def twiceOnAt {α : Type} (F : α → BlockM W Unit) (n : α) : BlockM W Unit := do F n; F n

theorem RefSpec.twiceOn {α : Type} (c₁ c₂ : α → BlockM CS Unit) (n : α) {F : α → BlockM W Unit}
    (h₁ : ∀ x, ⦃fun _ => True⦄ (c₁ x) ⪯[ofStateRepr view] (F x)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄)
    (h₂ : ∀ x, ⦃fun _ => True⦄ (c₂ x) ⪯[ofStateRepr view] (F x)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄) :
    ⦃fun _ => True⦄ (HolePatterns.twiceOn c₁ c₂ n) ⪯[ofStateRepr view] (twiceOnAt F n)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  Refinement.bind (h₁ n) fun _ _ => h₂ n

noncomputable def matchP (o : Option W) : BlockM CS Unit := cells [((1 : W), setC 3), (2, byMatch o)]

#guard_msgs in
distill_def matchA (o : Option W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twiceOn matchP matchP o) ⪯[ofStateRepr view] matchA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [matchP, byMatch, RefSpec.cells (I := fun _ => True), RefSpec.twiceOn] with finish

/--
info: def Distillery.Blocks.HolePatterns.matchA : Option W → BlockM W Unit :=
fun o =>
  twiceOnAt
    (fun x =>
      cellsAt
        (fun a =>
          if a = 1 then modifyIf (fun x => True) fun x => 3
          else
            match x with
            | none => modifyIf (fun x => True) fun x => 4
            | some y => modifyIf (fun x => True) fun x => y)
        (List.map Prod.fst [(1, setC 3), (2, byMatch x)]))
    o
-/
#guard_msgs in
#print matchA

noncomputable def condP (o : Bool) : BlockM CS Unit := cells [((1 : W), setC 3), (2, byCond o)]

#guard_msgs in
distill_def condA (o : Bool) : BlockM W Unit from
  ⦃fun _ => True⦄ (twiceOn condP condP o) ⪯[ofStateRepr view] condA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [condP, byCond, RefSpec.cells (I := fun _ => True), RefSpec.twiceOn] with finish

/--
info: def Distillery.Blocks.HolePatterns.condA : Bool → BlockM W Unit :=
fun o =>
  twiceOnAt
    (fun x =>
      cellsAt
        (fun a =>
          if a = 1 then modifyIf (fun x => True) fun x => 3
          else bif x then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x => 2)
        (List.map Prod.fst [(1, setC 3), (2, byCond x)]))
    o
-/
#guard_msgs in
#print condA

#guard_msgs in
distill_def diteA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => byDite x) (fun _ _ => setC 1) n) ⪯[ofStateRepr view] diteA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [byDite, RefSpec.twice (fun x _ => x) (fun _ _ => 5)] with finish

/--
info: def Distillery.Blocks.HolePatterns.diteA : W → BlockM W Unit :=
fun n =>
  twiceAt (fun x x_1 => x) (fun x x_1 => 5)
    (fun x => if h : x = 5 then modifyIf (fun x => True) fun x => 1 else modifyIf (fun x => True) fun x_1 => x) n
-/
#guard_msgs in
#print diteA

noncomputable def stopP (v : W) : BlockM CS Unit := setC v

#guard_msgs in
synth_def stopA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ _ => stopP 5) (fun x _ => setC x) n) ⪯[ofStateRepr view] stopA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by
    distill (errorOnMissingSpec := false) [RefSpec.twice (fun _ _ => 5) (fun x _ => x)]
    all_goals (unfold stopP; distill)

/--
info: def Distillery.Blocks.HolePatterns.stopA : W → BlockM W Unit :=
fun n => twiceAt (fun x x_1 => 5) (fun x x_1 => x) (fun x => modifyIf (fun x => True) fun x_1 => x) n
-/
#guard_msgs in
#print stopA

/--
error: No spec applicable to the program at the key [5] of a postponed hole: the abstract program does not match.
-/
#guard_msgs (substring := true) in
synth_def stopDiffA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun _ _ => do setC 6; stopP 5) (fun x _ => do setC x; setC 7) n) ⪯[ofStateRepr view] stopDiffA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by
    distill (errorOnMissingSpec := false) [RefSpec.twice (fun _ _ => 5) (fun x _ => x)]
    all_goals (unfold stopP; distill)

noncomputable def leakP (x : W) : BlockM CS Unit := do
  let y ← if x = 5 then pure x else pure 3
  setC y

/--
error: distill: the synthesized abstract program mentions a variable that the run introduced, such as the concrete state:
-/
#guard_msgs (substring := true) in
distill_def leakA (n : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (twice (fun x _ => leakP x) (fun x _ => leakP x) n) ⪯[ofStateRepr view] leakA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [leakP, RefSpec.twice (fun x _ => x) (fun x _ => x)] with finish

end Distillery.Blocks.HolePatterns
