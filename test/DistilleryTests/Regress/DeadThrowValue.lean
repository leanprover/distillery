import DistilleryTests.Setup.Blocks

/-!
# The result of a dead `throw`

In `let x ← if c = n then throw e else pure v; k x`, the branch `throw e >>= k` has the dead
continuation `k`, and the abstract program keeps `k` as dead code. The concrete result `x` of the
`throw` has the abstract result as its abstract value under every relation, so the abstract
continuation mentions no concrete variable. The specs of `k` ask for the value of `x` (`elseA`,
`matchA`), of the parameter of a join point (`joinA`), and of the components of a pair (`pairA`). The
test pins the deviation "one worklist" of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks.DeadThrowValue

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)
@[local distill_pure] distill_congr abs_add (· + · : BitVec 64 → BitVec 64 → BitVec 64)
@[local distill_pure] distill_congr abs_pair Prod.mk
@[local distill_pure] distill_congr abs_fst Prod.fst
@[local distill_pure] distill_congr abs_snd Prod.snd

@[local distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl
@[local distill high] theorem RefSpec.setW (v v' : BitVec 64) {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => PureRefinement v v' True Eq ∧ Q () () ⟨v, s.zf⟩⦄
      (setC v) ⪯[ofStateRepr view] (modifyIf (fun _ => True) fun _ => v' : BlockM (BitVec 64) Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  have h := (Blocks.RefSpec.setC v' (Q := Q) (E := E)).le_wrp
  simp only [meet_apply, meet_prop_eq_and] at hs
  obtain rfl := hs.1.1 trivial
  exact wrp_transport h Qa Ea s (by simp only [meet_apply, meet_prop_eq_and]; exact ⟨hs.1.2, hs.2⟩)

noncomputable def elseP (n c : BitVec 64) : BlockM CS Unit := do
  let x : BitVec 64 ← if c = n then throw (.lbl 3) else pure (c + 1)
  setC x

distill_def elseA (n c : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (elseP n c) ⪯[ofStateRepr view] elseA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [elseP]

/--
info: def Distillery.Blocks.DeadThrowValue.elseA : BitVec 64 → BitVec 64 → BlockM (BitVec 64) Unit :=
fun n c =>
  if c = n then do
    let av ← throw (Lbl.lbl 3)
    modifyIf (fun x => True) fun x => av
  else do
    let y ← pure (c + 1)
    modifyIf (fun x => True) fun x => y
-/
#guard_msgs in
#print elseA

noncomputable def matchP (o : Option (BitVec 64)) : BlockM CS Unit := do
  let x : BitVec 64 ← match o with
    | none => throw (.lbl 3)
    | some v => pure v
  setC x

distill_def matchA (o : Option (BitVec 64)) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (matchP o) ⪯[ofStateRepr view] matchA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [matchP]

/--
info: def Distillery.Blocks.DeadThrowValue.matchA : Option (BitVec 64) → BlockM (BitVec 64) Unit :=
fun o =>
  match o with
  | none => do
    let av ← throw (Lbl.lbl 3)
    modifyIf (fun x => True) fun x => av
  | some v => do
    let v ← pure v
    modifyIf (fun x => True) fun x => v
-/
#guard_msgs in
#print matchA

noncomputable def joinP (n c : BitVec 64) : BlockM CS Unit := do
  let x : BitVec 64 ← if c = n then throw (.lbl 3) else pure (c + 1)
  setC x
  setC (x + n)

distill_def joinA (n c : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (joinP n c) ⪯[ofStateRepr view] joinA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [joinP]

/--
info: def Distillery.Blocks.DeadThrowValue.joinA : BitVec 64 → BitVec 64 → BlockM (BitVec 64) Unit :=
fun n c =>
  have __do_jp := fun x => do
    modifyIf (fun x => True) fun x_1 => x
    modifyIf (fun x => True) fun x_1 => x + n;
  if c = n then do
    let av ← throw (Lbl.lbl 3)
    __do_jp av
  else do
    let _ ← pure (c + 1)
    __do_jp (c + 1)
-/
#guard_msgs in
#print joinA

noncomputable def pairP (n c : BitVec 64) : BlockM CS Unit := do
  let (x, y) : BitVec 64 × BitVec 64 ← if c = n then throw (.lbl 3) else pure (c, n)
  setC x
  setC y

distill_def pairA (n c : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (pairP n c) ⪯[ofStateRepr view] pairA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [pairP]

/--
info: def Distillery.Blocks.DeadThrowValue.pairA : BitVec 64 → BitVec 64 → BlockM (BitVec 64) Unit :=
fun n c =>
  have __do_jp := fun x => do
    modifyIf (fun x => True) fun x_1 => x.fst
    modifyIf (fun x => True) fun x_1 => x.snd;
  if c = n then do
    let a ← throw (Lbl.lbl 3)
    __do_jp (a.fst, a.snd)
  else do
    let a ← pure (c, n)
    __do_jp (a.fst, a.snd)
-/
#guard_msgs in
#print pairA

end Distillery.Blocks.DeadThrowValue
