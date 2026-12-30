import DistilleryTests.Regress.HolePatterns

/-!
# The forms of a `have` and of a join point

- A program can bind a join point by the name `__vcgen_jp`, with an optional decimal suffix. The abstract
  program of `namedP` has the join point once, as for `__do_jp`.
- The option `+jp` registers a join point only if the abstract program is a hole. In the example after
  `namedA`, the abstract program is given.
- The program of `appliedP` is a `have` applied to an argument. The abstract program keeps the `have`.

The test pins the patches of `registerJoinPoint` and `wpLet?` (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.HolePatterns

attribute [local distill_pure low] PureRefinement.refl
attribute [local distill_pure] abs_pair abs_add
attribute [local distill high] RefSpec.setW

noncomputable def namedP (b : Bool) (v : W) : BlockM CS Unit :=
  have __vcgen_jp2 := fun (x : W) => (do setC x; setC (x + 1) : BlockM CS Unit)
  if b then __vcgen_jp2 (v + 1) else __vcgen_jp2 (v + 2)

distill_def namedA (b : Bool) (v : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (namedP b v) ⪯[ofStateRepr view] namedA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [namedP] with finish

/--
info: def Distillery.Blocks.HolePatterns.namedA : Bool → W → BlockM W Unit :=
fun b v =>
  have __vcgen_jp2 := fun x => do
    modifyIf (fun x => True) fun x_1 => x
    modifyIf (fun x => True) fun x_1 => x + 1;
  if b = true then __vcgen_jp2 (v + 1) else __vcgen_jp2 (v + 2)
-/
#guard_msgs in
#print namedA

example (b : Bool) (v : W) :
    ⦃fun _ => True⦄ (namedP b v) ⪯[ofStateRepr view] (namedA b v)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  unfold namedA
  distill +jp [namedP] with finish

noncomputable def appliedP (v : W) : BlockM CS Unit :=
  (have x := v + 1; fun (y : W) => (do setC x; setC (x + y) : BlockM CS Unit)) v

distill_def appliedA (v : W) : BlockM W Unit from
  ⦃fun _ => True⦄ (appliedP v) ⪯[ofStateRepr view] appliedA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [appliedP] with finish

/--
info: def Distillery.Blocks.HolePatterns.appliedA : W → BlockM W Unit :=
fun v =>
  have x := v + 1;
  do
  modifyIf (fun x => True) fun x_1 => x
  modifyIf (fun x => True) fun x_1 => x + v
-/
#guard_msgs in
#print appliedA

end Distillery.Blocks.HolePatterns
