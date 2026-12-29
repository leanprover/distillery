import DistilleryTests.Setup.Blocks

/-!
# A `throw` discards its continuation

The branch `throw e` of `let x ← if c = n then throw e else pure v; k x` becomes `throw e >>= k`.
The spec `RefSpec.throw_bind_ExceptT` relates it to `throw e'`, so the abstract program has no dead
continuation (`branchA`, `blockA`), also when the abstract value of `x` has another type than `x`
(`wordA`). The specs relate a `throw` with a continuation to a given abstract program with or
without a continuation, for `ExceptT` and for `Except`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks.ThrowBind

variable {α : Type}
@[local distill_pure] distill_congr abs_eq (· = · : α → α → Prop)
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

noncomputable def branchP (n c : BitVec 64) : BlockM CS Unit := do
  let x : BitVec 64 ← if c = n then throw (.lbl 3) else pure c
  setC x

distill_def branchA (n c : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (branchP n c) ⪯[ofStateRepr view] branchA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [branchP]

/--
info: def Distillery.Blocks.ThrowBind.branchA : BitVec 64 → BitVec 64 → BlockM (BitVec 64) Unit :=
fun n c =>
  have __do_jp := fun x => modifyIf (fun x => True) fun x_1 => x;
  if c = n then throw (Lbl.lbl 3)
  else do
    let c ← pure c
    __do_jp c
-/
#guard_msgs in
#print branchA

noncomputable def blockP (n c : BitVec 64) : BlockM CS Unit := do
  let x : BitVec 64 ← if c = n then do setC n; throw (.lbl 3) else pure c
  setC x

distill_def blockA (n c : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (blockP n c) ⪯[ofStateRepr view] blockA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [blockP]

/--
info: def Distillery.Blocks.ThrowBind.blockA : BitVec 64 → BitVec 64 → BlockM (BitVec 64) Unit :=
fun n c =>
  have __do_jp := fun x => modifyIf (fun x => True) fun x_1 => x;
  if c = n then do
    modifyIf (fun x => True) fun x => n
    throw (Lbl.lbl 3)
  else do
    let c ← pure c
    __do_jp c
-/
#guard_msgs in
#print blockA

def IsNat (x : BitVec 64) (n : Nat) : Prop := x = BitVec.ofNat 64 n

noncomputable def setNat (v : BitVec 64) : BlockM CS Unit := setC v

@[local distill] theorem RefSpec.setNat (v : BitVec 64) (n : Nat) {Q : Unit → Unit → CS → Prop}
    {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩} :
    ⦃fun s => PureRefinement v n True IsNat ∧ Q () () ⟨v, s.zf⟩⦄
      (ThrowBind.setNat v) ⪯[ofStateRepr view]
        (modifyIf (fun _ => True) fun _ => BitVec.ofNat 64 n : BlockM (BitVec 64) Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea s hs => ?_⟩
  have h := (Blocks.RefSpec.setC (BitVec.ofNat 64 n) (Q := Q) (E := E)).le_wrp
  simp only [meet_apply, meet_prop_eq_and] at hs
  obtain rfl := hs.1.1 trivial
  exact wrp_transport h Qa Ea s (by simp only [meet_apply, meet_prop_eq_and]; exact ⟨hs.1.2, hs.2⟩)

@[local distill_pure] theorem isNat_add {x y : BitVec 64} {i j : Nat} {P₁ P₂ : Prop} (h₁ : PureRefinement x i P₁ IsNat) (h₂ : PureRefinement y j P₂ IsNat) : PureRefinement (x + y) (i + j) (P₁ ∧ P₂) IsNat := fun ⟨a, b⟩ => by rw [IsNat, h₁ a, h₂ b, BitVec.ofNat_add]
noncomputable def wordP (n c : BitVec 64) : BlockM CS Unit := do
  let x : BitVec 64 ← if n = c then throw (.lbl 3) else pure c
  setNat x
  setNat (x + x)

distill_def wordA (n c : BitVec 64) (k : Nat) : BlockM (BitVec 64) Unit from
  ⦃fun _ => PureRefinement c k True IsNat⦄ (wordP n c) ⪯[ofStateRepr view] wordA
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wordP]

/--
info: def Distillery.Blocks.ThrowBind.wordA : BitVec 64 → BitVec 64 → Nat → BlockM (BitVec 64) Unit :=
fun n c k =>
  have __do_jp := fun x => do
    modifyIf (fun x => True) fun x_1 => BitVec.ofNat 64 x
    modifyIf (fun x => True) fun x_1 => BitVec.ofNat 64 (x + x);
  if n = c then throw (Lbl.lbl 3)
  else do
    let k ← pure k
    __do_jp k
-/
#guard_msgs in
#print wordA

section
variable (e : Nat)

example : ⦃fun _ => True⦄ (throw (.lbl e) >>= setC : BlockM CS Unit) ⪯[ofStateRepr view]
    (throw (.lbl e) : BlockM (BitVec 64) Unit)
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill with finish

example : ⦃fun _ => True⦄ (throw (.lbl e) >>= setC : BlockM CS Unit) ⪯[ofStateRepr view]
    (throw (.lbl e) >>= fun x => modifyIf (fun _ => True) fun _ => x : BlockM (BitVec 64) Unit)
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ := by
  distill with finish

example (k : Nat → Except Nat Nat) : ⦃True⦄ (throw e >>= k : Except Nat Nat) ⪯[Concretization.id]
    (throw e : Except Nat Nat) ⦃fun _ _ => True; fun a b => a = b⦄ := by
  distill with finish

example (k k' : Nat → Except Nat Nat) :
    ⦃True⦄ (throw e >>= k : Except Nat Nat) ⪯[Concretization.id]
      (throw e >>= k' : Except Nat Nat) ⦃fun _ _ => True; fun a b => a = b⦄ := by
  distill with finish

end

end Distillery.Blocks.ThrowBind
