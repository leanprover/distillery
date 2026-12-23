import DistilleryTests.Setup.Blocks

/-!
# One hole at three closed keys

The rule `RefSpec.cells` asks for one refinement per cell, and each refinement has the abstract
program `F k` at the key `k` of its cell. The run reaches the hole `?F` at the three closed keys
`1`, `2` and `3`, postpones `?F`, and continues each goal at the cell `?Gᵢ` of its key. At the key
`2`, the simp set of the run decides `2 = 1` to `False`. After the run, `?F` is the chain
`fun a => if a = 1 then ?G₁ else if a = 2 then ?G₂ else ?G₃`, without a test on the last key.

The keys of `ko` are `none`, `some "a"` and `some "b"`. The run decides `some "a" = none` by the
distinct constructors, and `some "b" = some "a"` by the simp entry `Option.some.injEq` and the
string literals.

The test pins the deviation "synthesis holes in their context" (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.ClosedKeySplit

attribute [local distill_simp] Option.some.injEq

distill_def ks : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(1, setC 5), (2, setC 6), (3, setC 7)]) ⪯[ofStateRepr view] ks
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.cells (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.ClosedKeySplit.ks : BlockM (BitVec 64) Unit :=
cellsAt
  (fun a =>
    if a = 1 then modifyIf (fun x => True) fun x => 5
    else if a = 2 then modifyIf (fun x => True) fun x => 6 else modifyIf (fun x => True) fun x => 7)
  (List.map Prod.fst [(1, setC 5), (2, setC 6), (3, setC 7)])
-/
#guard_msgs in
#print ks

distill_def ko : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [((none : Option String), setC 5), (some "a", setC 6), (some "b", setC 7)])
    ⪯[ofStateRepr view] ko ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [RefSpec.cells (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.ClosedKeySplit.ko : BlockM (BitVec 64) Unit :=
cellsAt
  (fun a =>
    if a = none then modifyIf (fun x => True) fun x => 5
    else if a = some "a" then modifyIf (fun x => True) fun x => 6 else modifyIf (fun x => True) fun x => 7)
  (List.map Prod.fst [(none, setC 5), (some "a", setC 6), (some "b", setC 7)])
-/
#guard_msgs in
#print ko

end Distillery.Blocks.ClosedKeySplit
