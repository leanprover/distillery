import DistilleryTests.Setup.Blocks

/-!
# A postponed hole at free variables

The rule `wrp_keysThen` asks for one refinement `c₁ k ⪯ F k` per closed key `k` of the list `ks`,
and then for the refinement `c₂ x ⪯ F x` at a free variable `x`. The run postpones the hole `?F` at
the closed keys, and the goal at `x` fills `?F` by the delayed assignment `?F x := ?b`. After the
run, each visit of a closed key `k` with the cell `?G` checks `?b[x := k] ≡ ?G`.

- In `ka`, the key is `5`, and `c₁` and `c₂` ignore their argument: `?F := fun x => set 7`.
- In `kb`, `c₁` and `c₂` are `setC`: the cell at `5` is `set 5`, and `?b[x := 5]` is `set 5`.
- In `kc`, `c₁` is `fun _ => setC 6` and `c₂` is `setC`: the cell at `5` is `set 6`, and
  `?b[x := 5]` is `set 5`. The run fails with the error of the spec of `setC 6` at the key `5`.
- In `kd`, the keys are `5` and `6`, with two checks.

The rule `wrp_openThen` asks for the refinement at `x` first. The goal at `x` fills `?F`, and the
goals at the closed keys meet the filled hole: `kr` gives `?F := fun x => set x`. In `krc`, the
goal at the key `5` meets `set 5` for the concrete `setC 6`, and no spec applies. In `kp`, the goal
of the cell at the open key `k` reaches `?F` at the argument `(k, setC k).fst`. This argument is no
free variable, so no goal fills `?F` at it, and no spec applies to `setC k`.

Here `set v` stands for `modifyIf (fun _ => True) fun _ => v`.

The test pins the deviation "synthesis holes in their context" (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PostponedOpenArg

variable {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}

theorem wrp_forM (ks : List (BitVec 64)) (c : BitVec 64 → BlockM CS Unit)
    {F : BitVec 64 → BlockM (BitVec 64) Unit}
    (h : ∀ k ∈ ks, I ⊑ wrp (ofStateRepr view) (c k) (F k) (fun _ _ => I) E) :
    I ⊑ wrp (ofStateRepr view) (ks.forM c) (ks.forM F) (fun _ _ => I) E := by
  induction ks with
  | nil => exact wrp_pure (Q := fun _ _ => I) () ()
  | cons k rest ih =>
    exact PartialOrder.rel_trans (PartialOrder.rel_trans (h k List.mem_cons_self)
      (wrp_mono_post fun _ _ => ih fun x hx => h x (List.mem_cons_of_mem _ hx))) RefSpec.bind.le_wrp

def keysThen (ks : List (BitVec 64)) (c₁ c₂ : BitVec 64 → BlockM CS Unit) (n : BitVec 64) :
    BlockM CS Unit :=
  ks.forM c₁ >>= fun _ => c₂ n

def keysThenAt (F : BitVec 64 → BlockM (BitVec 64) Unit) (ks : List (BitVec 64)) (n : BitVec 64) :
    BlockM (BitVec 64) Unit :=
  ks.forM F >>= fun _ => F n

def openThen (ks : List (BitVec 64)) (c₁ c₂ : BitVec 64 → BlockM CS Unit) (n : BitVec 64) :
    BlockM CS Unit :=
  c₂ n >>= fun _ => ks.forM c₁

def openThenAt (F : BitVec 64 → BlockM (BitVec 64) Unit) (ks : List (BitVec 64)) (n : BitVec 64) :
    BlockM (BitVec 64) Unit :=
  F n >>= fun _ => ks.forM F

theorem wrp_keysThen (ks : List (BitVec 64)) (c₁ c₂ : BitVec 64 → BlockM CS Unit) (n : BitVec 64)
    {F : BitVec 64 → BlockM (BitVec 64) Unit}
    (h : ∀ k ∈ ks, I ⊑ wrp (ofStateRepr view) (c₁ k) (F k) (fun _ _ => I) E)
    (h' : ∀ x, I ⊑ wrp (ofStateRepr view) (c₂ x) (F x) (fun _ _ => I) E) :
    I ⊑ wrp (ofStateRepr view) (keysThen ks c₁ c₂ n) (keysThenAt F ks n) (fun _ _ => I) E :=
  PartialOrder.rel_trans
    (PartialOrder.rel_trans (wrp_forM ks c₁ h) (wrp_mono_post fun _ _ => h' n)) RefSpec.bind.le_wrp

theorem wrp_openThen (ks : List (BitVec 64)) (c₁ c₂ : BitVec 64 → BlockM CS Unit) (n : BitVec 64)
    {F : BitVec 64 → BlockM (BitVec 64) Unit}
    (h' : ∀ x, I ⊑ wrp (ofStateRepr view) (c₂ x) (F x) (fun _ _ => I) E)
    (h : ∀ k ∈ ks, I ⊑ wrp (ofStateRepr view) (c₁ k) (F k) (fun _ _ => I) E) :
    I ⊑ wrp (ofStateRepr view) (openThen ks c₁ c₂ n) (openThenAt F ks n) (fun _ _ => I) E :=
  PartialOrder.rel_trans
    (PartialOrder.rel_trans (h' n) (wrp_mono_post fun _ _ => wrp_forM ks c₁ h)) RefSpec.bind.le_wrp

distill_def ka (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (keysThen [5] (fun _ => setC 7) (fun _ => setC 7) n) ⪯[ofStateRepr view] ka
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_keysThen (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.PostponedOpenArg.ka : BitVec 64 → BlockM (BitVec 64) Unit :=
fun n => keysThenAt (fun x => modifyIf (fun x => True) fun x => 7) [5] n
-/
#guard_msgs in
#print ka

distill_def kb (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (keysThen [5] setC setC n) ⪯[ofStateRepr view] kb
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_keysThen (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.PostponedOpenArg.kb : BitVec 64 → BlockM (BitVec 64) Unit :=
fun n => keysThenAt (fun x => modifyIf (fun x => True) fun x_1 => x) [5] n
-/
#guard_msgs in
#print kb

/--
error: No spec applicable to the program at the key [5] of a postponed hole: the abstract program does not match. Candidates were [SpecProof.global Distillery.Blocks.wrp_setC].
The program:
  setC 6
The abstract program of the hole at the key:
  modifyIf (fun x => True) fun x => 5
The abstract program that the goal at the key synthesizes:
  modifyIf (fun x => True) fun x => 6
-/
#guard_msgs in
distill_def kc (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (keysThen [5] (fun _ => setC 6) setC n) ⪯[ofStateRepr view] kc
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_keysThen (I := fun _ => True)] with finish

distill_def kd (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (keysThen [5, 6] setC setC n) ⪯[ofStateRepr view] kd
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_keysThen (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.PostponedOpenArg.kd : BitVec 64 → BlockM (BitVec 64) Unit :=
fun n => keysThenAt (fun x => modifyIf (fun x => True) fun x_1 => x) [5, 6] n
-/
#guard_msgs in
#print kd

distill_def kr (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (openThen [5, 6] setC setC n) ⪯[ofStateRepr view] kr
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_openThen (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.PostponedOpenArg.kr : BitVec 64 → BlockM (BitVec 64) Unit :=
fun n => openThenAt (fun x => modifyIf (fun x => True) fun x_1 => x) [5, 6] n
-/
#guard_msgs in
#print kr

/--
error: No spec applicable to program setC
  6 in monad ExceptT Lbl (StateT CS Demonic). Candidates were [SpecProof.global Distillery.Blocks.wrp_setC].
-/
#guard_msgs in
distill_def krc (n : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (openThen [5] (fun _ => setC 6) setC n) ⪯[ofStateRepr view] krc
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_openThen (I := fun _ => True)] with finish

/--
error: No spec applicable to program setC
  k in monad ExceptT Lbl (StateT CS Demonic). Candidates were [SpecProof.global Distillery.Blocks.wrp_setC].
-/
#guard_msgs in
distill_def kp (k : BitVec 64) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cells [(k, setC k), (5, setC 5)]) ⪯[ofStateRepr view] kp
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_cells (I := fun _ => True)] with finish

end Distillery.Blocks.PostponedOpenArg
