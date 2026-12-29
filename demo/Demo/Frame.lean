import Demo.Regs

/-!
# The stack frame

A program over the data memory refines a program over a state `FState` with two memories: the
cells of the stack frame of the running function, and the data memory outside the frame. The
concretization `ofStateRepr (FState.split bs)` splits the memory at the blocks `bs` of the frame:
`frame` holds the cells inside `bs`, and `dmem` holds all other cells.

For a function with the stack pointer `r₀` at entry, `k` reserved words below the return slot and
`n` words of stack arguments above it, the frame is the single block `Fr r₀ k n` from `r₀ - 8k` to
`r₀ + 8 + 8n`. It holds the reserved words, the return slot at `r₀` and the stack arguments.

The abstract program accesses one of the two memories with `zoom`. The relation `Addr` relates a
concrete address to a pair of a region and an abstract address. The hypothesis `rsp ≐ₛ x` relates
the stack pointer `rsp` to `(Region.frame, x)`. The `@[distill_pure]` rules `addr_add` and
`addr_sub` keep the region of the base address through offsets, and `addr_dmem` puts an address
without an `Addr` hypothesis in `dmem`. An access goes to the region of its address. An access to `frame` has the
verification condition that it lies inside `bs`, and an access to `dmem` has the condition that it
is apart from `bs`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Kraken

/-! ## States -/

inductive Region where
  | dmem
  | frame

@[ext] structure FState where
  dmem : DataMem
  frame : DataMem

namespace FState

def get : FState → Region → DataMem
  | s, .dmem => s.dmem
  | s, .frame => s.frame

def set : FState → Region → DataMem → FState
  | s, .dmem, m => { s with dmem := m }
  | s, .frame, m => { s with frame := m }

def split (bs : List (BitVec 64 × Nat)) (m : DataMem) : FState :=
  ⟨m.filter fun b _ => !decide (Mem.Blocks.Inside b 1 bs), m.restrict bs⟩

@[simp] theorem get_set (s : FState) (r : Region) (m : DataMem) : (s.set r m).get r = m := by
  cases r <;> rfl

@[simp] theorem set_set (s : FState) (r : Region) (m m' : DataMem) :
    (s.set r m).set r m' = s.set r m' := by
  cases r <;> rfl

@[simp] theorem set_get (s : FState) (r : Region) : s.set r (s.get r) = s := by
  cases r <;> rfl

@[simp] theorem set_dmem_self (s : FState) : s.set .dmem s.dmem = s := rfl

@[simp, grind =] theorem dmem_set_dmem (s : FState) (m : DataMem) : (s.set .dmem m).dmem = m := rfl

@[simp, grind =] theorem frame_set_dmem (s : FState) (m : DataMem) : (s.set .dmem m).frame = s.frame := rfl

@[simp, grind =] theorem frame_set_frame (s : FState) (m : DataMem) : (s.set .frame m).frame = m := rfl

@[simp, grind =] theorem dmem_set_frame (s : FState) (m : DataMem) : (s.set .frame m).dmem = s.dmem := rfl

theorem get_set_of_ne (s : FState) {r r' : Region} (h : r ≠ r') (m : DataMem) :
    (s.set r m).get r' = s.get r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

theorem set_comm (s : FState) {r r' : Region} (h : r ≠ r') (m m' : DataMem) :
    (s.set r m).set r' m' = (s.set r' m').set r m := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

end FState

attribute [distill_simp, kraken_sym_simp] FState.dmem_set_dmem FState.frame_set_dmem FState.frame_set_frame
  FState.dmem_set_frame

/-- The frame of a function with the stack pointer `r₀` at entry: `k` reserved words, the return
slot and `n` words of stack arguments. -/
def Fr (r₀ : BitVec 64) (k n : Nat) : List (BitVec 64 × Nat) :=
  [(r₀ - BitVec.ofNat 64 (8 * k), 8 * k + 8 + 8 * n)]

@[grind =] theorem inside_Fr {a r₀ : BitVec 64} {n k j : Nat} :
    Mem.Blocks.Inside a n (Fr r₀ k j)
      = ((a - (r₀ - BitVec.ofNat 64 (8 * k))).toNat + n ≤ 8 * k + 8 + 8 * j) := by
  simp only [Fr, Mem.Blocks.Inside, or_false]

theorem loadInt_storeInt_of_sub {m : DataMem} {a x : BitVec 64} {n k : Nat} (v : Int)
    (h₁ : n ≤ (x - a).toNat) (h₂ : k ≤ (a - x).toNat) :
    (m.storeInt a n v).loadInt x k = m.loadInt x k :=
  Mem.loadInt_storeInt_of_disjoint (Mem.Blocks.Disjoint.of_sub h₁ h₂) v

grind_pattern loadInt_storeInt_of_sub => (Mem.storeInt m a n v).loadInt x k

theorem loadInt_storeInt_of_disjoint_inside {m : DataMem} {a x : BitVec 64} {n k : Nat}
    {bs : List (BitVec 64 × Nat)} (v : Int) (hd : Mem.Blocks.Disjoint [(a, n)] bs)
    (hx : Mem.Blocks.Inside x k bs) : (m.storeInt a n v).loadInt x k = m.loadInt x k :=
  Mem.loadInt_storeInt_of_disjoint (hd.of_inside' hx (Mem.Blocks.Inside.base (Nat.le_refl n))) v

grind_pattern loadInt_storeInt_of_disjoint_inside =>
  (Mem.storeInt m a n v).loadInt x k, Mem.Blocks.Disjoint [(a, n)] bs

/-! ## The split -/

section
variable {bs : List (BitVec 64 × Nat)} {m : DataMem}

theorem get?_split_frame (b : BitVec 64) :
    (FState.split bs m).frame.get? b = if Mem.Blocks.Inside b 1 bs then m.get? b else none :=
  Mem.get?_restrict m bs b

theorem get?_split_dmem (b : BitVec 64) :
    (FState.split bs m).dmem.get? b = if Mem.Blocks.Inside b 1 bs then none else m.get? b := by
  simp only [FState.split, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter']
  by_cases h : Mem.Blocks.Inside b 1 bs <;> cases m[b]? <;> simp [h, Option.filter]

/-- The access of `n` bytes at `a` lies in the region `r`. -/
def InRegion (bs : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) : Region → Prop
  | .frame => Mem.Blocks.Inside a n bs
  | .dmem => Mem.Blocks.Disjoint [(a, n)] bs

theorem InRegion.get? {a : BitVec 64} {n : Nat} {r : Region} (h : InRegion bs a n r) {i : Nat}
    (hi : i < n) : ((FState.split bs m).get r).get? (a + BitVec.ofNat 64 i) = m.get? (a + BitVec.ofNat 64 i) := by
  cases r
  · have hd : ¬ Mem.Blocks.Inside (a + BitVec.ofNat 64 i) 1 bs :=
      h _ ((Mem.Blocks.Inside.base (Nat.le_refl n)).add_ofNat hi)
    simp only [FState.get, get?_split_dmem, hd, ite_false]
  · simp only [FState.get, get?_split_frame, h.add_ofNat hi, ite_true]

theorem InRegion.loadInt {a : BitVec 64} {n : Nat} {r : Region} (h : InRegion bs a n r) :
    Mem.loadInt ((FState.split bs m).get r) a n = Mem.loadInt m a n :=
  Mem.loadInt_congr fun _ hi => h.get? hi

theorem InRegion.split_storeInt {a : BitVec 64} {n : Nat} {r : Region} (h : InRegion bs a n r)
    (v : Int) :
    FState.split bs (Mem.storeInt m a n v)
      = (FState.split bs m).set r (Mem.storeInt ((FState.split bs m).get r) a n v) := by
  have hin : ∀ b, b ∈ (Int.toBytes n v).At a → Mem.Blocks.Inside b 1 [(a, n)] := fun b hb => by
    rw [mem_At_iff, Int.toBytes_length] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact (Mem.Blocks.Inside.base (Nat.le_refl n)).add_ofNat hi
  cases r
  · have hd : ∀ b, b ∈ (Int.toBytes n v).At a → ¬ Mem.Blocks.Inside b 1 bs := fun b hb => h b (hin b hb)
    simp only [FState.set, FState.get]
    apply FState.ext <;> apply Std.ExtHashMap.ext_getElem? <;> intro b <;>
      simp only [← Std.ExtHashMap.get?_eq_getElem?, get?_split_dmem, get?_split_frame, Mem.get?_storeInt]
    · by_cases hb : b ∈ (Int.toBytes n v).At a
      · simp [hd b hb]
      · rw [Std.ExtHashMap.get?_eq_getElem? (a := b), Std.ExtHashMap.getElem?_eq_none hb]
        simp
    · by_cases hb : b ∈ (Int.toBytes n v).At a
      · simp [hd b hb]
      · rw [Std.ExtHashMap.get?_eq_getElem? (a := b), Std.ExtHashMap.getElem?_eq_none hb]
        simp
  · have hf : ∀ b, b ∈ (Int.toBytes n v).At a → Mem.Blocks.Inside b 1 bs := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hb
      rw [Int.toBytes_length] at hi
      exact h.add_ofNat hi
    simp only [FState.set, FState.get]
    apply FState.ext <;> apply Std.ExtHashMap.ext_getElem? <;> intro b <;>
      simp only [← Std.ExtHashMap.get?_eq_getElem?, get?_split_dmem, get?_split_frame, Mem.get?_storeInt]
    · by_cases hb : b ∈ (Int.toBytes n v).At a
      · simp [hf b hb]
      · rw [Std.ExtHashMap.get?_eq_getElem? (a := b), Std.ExtHashMap.getElem?_eq_none hb]
        simp
    · by_cases hb : b ∈ (Int.toBytes n v).At a
      · simp [hf b hb]
      · rw [Std.ExtHashMap.get?_eq_getElem? (a := b), Std.ExtHashMap.getElem?_eq_none hb]
        simp

end

/-! ## Programs that keep an invariant

A refinement under `γ.withInv I` is a refinement under `γ` whose precondition states `I`. -/

theorem Refinement.of_withInv {σc σa CV AV : Type} {γ : Concretization (σc → Prop) (σa → Prop)}
    {I P : σc → Prop} {c : StateT σc Demonic CV} {a : StateT σa Demonic AV}
    {Q : CV → AV → σc → Prop} {E : EStack⟨⟩} (h : ⦃P⦄ c ⪯[γ.withInv I] a ⦃Q; E⦄) :
    ⦃fun s => P s ∧ I s⦄ c ⪯[γ] a ⦃Q; E⦄ := by
  refine ⟨PartialOrder.rel_trans ?_ (PartialOrder.rel_trans (Refinement.withInv_iff.mp h).le_wrp
    (wrp_mono_post fun _ _ => meet_le_right _ _))⟩
  intro s hs
  simpa only [meet_apply, meet_prop_eq_and] using And.symm hs

/-! ## Programs over one region -/

/-- Run the program `x` over the data memory on the region `r` of the state. -/
def zoom {α : Type} (r : Region) (x : BlockM DataMem α) : BlockM FState α :=
  ExceptT.mk fun s => (fun p => (p.1, s.set r p.2)) <$> x.run.run (s.get r)

theorem wp_zoom {α : Type} (r : Region) (x : BlockM DataMem α) (Q : α → FState → Prop)
    (E : (Int64 → FState → Prop) × EStack⟨⟩) (s : FState) :
    wp (zoom r x) Q E s
      = wp x (fun v m => Q v (s.set r m)) (fun l m => E.1 l (s.set r m), estack⟨⟩) (s.get r) := by
  rw [wp_BlockM_eq, wp_BlockM_eq, zoom, ExceptT.run_mk, StateT.run, Demonic.wp_map_eq]
  congr 1
  funext p
  rcases p with ⟨_ | _, _⟩ <;> rfl

/-! ## Addresses -/

/-- The concrete address `a` is the abstract address `p.2` in the region `p.1`. -/
def Addr (a : BitVec 64) (p : Region × BitVec 64) : Prop := a = p.2

@[grind =] theorem addr_eq {a : BitVec 64} {p : Region × BitVec 64} : Addr a p = (a = p.2) := rfl

/-- `a ≐ₛ x`: the concrete stack address `a` is the abstract address `x` in `frame`. -/
scoped notation:50 c:51 " ≐ₛ " x:51 => PureRefinement c (Region.frame, x) True Addr

/-- The access of `n` bytes at `a` is inside the frame if it goes to `frame`. -/
def FrameOk (bs : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) : Region → Prop
  | .frame => Mem.Blocks.Inside a n bs
  | .dmem => True

@[simp, grind =] theorem frameOk_frame {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} :
    FrameOk bs a n .frame = Mem.Blocks.Inside a n bs := rfl

@[simp, grind =] theorem frameOk_dmem {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} :
    FrameOk bs a n .dmem = True := rfl

attribute [distill_simp] frameOk_frame frameOk_dmem

/-- The access of `n` bytes at `a` is apart from the frame if it goes to `dmem`. -/
def DmemOk (bs : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) : Region → Prop
  | .frame => True
  | .dmem => Mem.Blocks.Disjoint [(a, n)] bs

@[simp, grind =] theorem dmemOk_frame {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} :
    DmemOk bs a n .frame = True := rfl

@[simp, grind =] theorem dmemOk_dmem {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} :
    DmemOk bs a n .dmem = Mem.Blocks.Disjoint [(a, n)] bs := rfl

theorem InRegion.of_ok {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} {r : Region}
    (hf : FrameOk bs a n r) (hd : DmemOk bs a n r) : InRegion bs a n r := by
  cases r
  · exact hd
  · exact hf

/-- The access of `n` bytes at the concrete address `a` goes to the region `p.1` at the abstract
address `p.2`. -/
def Located (bs : List (BitVec 64 × Nat)) (n : Nat) (a : BitVec 64) (p : Region × BitVec 64) : Prop :=
  a = p.2 ∧ FrameOk bs a n p.1

/-- Load from the region `r`, undefined behaviour if the access goes to `dmem` and overlaps the
frame `bs`. -/
noncomputable def loadIn (bs : List (BitVec 64 × Nat)) (r : Region) (n : Nat) (a : BitVec 64) :
    BlockM FState (BitVec 64) := do
  StateT.assert fun (_ : FState) => DmemOk bs a n r
  zoom r (load n a)

/-- Store into the region `r`, undefined behaviour if the access goes to `dmem` and overlaps the
frame `bs`. -/
noncomputable def storeIn (bs : List (BitVec 64 × Nat)) (r : Region) (n : Nat) (a v : BitVec 64) :
    BlockM FState Unit := do
  StateT.assert fun (_ : FState) => DmemOk bs a n r
  zoom r (store n a v)

theorem loadIn_frame {bs : List (BitVec 64 × Nat)} {n : Nat} {a : BitVec 64} :
    loadIn bs .frame n a = zoom .frame (load n a) := by
  rw [loadIn, dmemOk_frame, assert_true_bind]

theorem storeIn_frame {bs : List (BitVec 64 × Nat)} {n : Nat} {a v : BitVec 64} :
    storeIn bs .frame n a v = zoom .frame (store n a v) := by
  rw [storeIn, dmemOk_frame, assert_true_bind]

theorem wp_assert_bind {σ α : Type} (g : σ → Prop) (x : BlockM σ α) (Q : α → σ → Prop)
    (E : (Int64 → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp (do StateT.assert g; x : BlockM σ α) Q E s = (g s ∧ wp x Q E s) := by
  rw [MonadicWP.wp_bind_eq, wp_monadLift_ExceptT_eq, StateT.wp_assert_eq]

section
variable {a b x y : BitVec 64} {P₁ P₂ : Prop} {bs : List (BitVec 64 × Nat)} {n : Nat}

@[distill_pure] theorem addr_add {r : Region} (h₁ : PureRefinement a (r, x) P₁ Addr)
    (h₂ : PureRefinement b y P₂ Eq) : PureRefinement (a + b) (r, x + y) (P₁ ∧ P₂) Addr :=
  fun ⟨hp₁, hp₂⟩ => show _ + _ = _ + _ from (h₁ hp₁) ▸ (h₂ hp₂) ▸ rfl

@[distill_pure] theorem addr_sub {r : Region} (h₁ : PureRefinement a (r, x) P₁ Addr)
    (h₂ : PureRefinement b y P₂ Eq) : PureRefinement (a - b) (r, x - y) (P₁ ∧ P₂) Addr :=
  fun ⟨hp₁, hp₂⟩ => show _ - _ = _ - _ from (h₁ hp₁) ▸ (h₂ hp₂) ▸ rfl

@[distill_pure 40] theorem addr_dmem (h : PureRefinement a x P₁ Eq) :
    PureRefinement a (Region.dmem, x) P₁ Addr :=
  h

@[distill_pure 50] theorem loc {r : Region} (h : PureRefinement a (r, x) P₁ Addr) :
    PureRefinement a (r, x) (P₁ ∧ FrameOk bs a n r) (Located bs n) :=
  fun ⟨hp, hf⟩ => ⟨h hp, hf⟩

end

/-! ## Steps -/

section
variable {bs : List (BitVec 64 × Nat)} {E : (Int64 → Int64 → DataMem → Prop) × EStack⟨⟩}

@[distill] theorem RefSpec.load_loadIn {Q : BitVec 64 → BitVec 64 → DataMem → Prop} (n : Nat)
    (a : BitVec 64) (r : Region) (x : BitVec 64) (P : Prop) :
    ⦃fun m => PureRefinement a (r, x) P (Located bs n) ∧ P ∧
      (DmemOk bs a n r → ∀ y, BitVec.ofInt 64 ((Mem.loadInt m a n).get! % 2 ^ (8 * n)) ≐ y →
        Q (BitVec.ofInt 64 ((Mem.loadInt m a n).get! % 2 ^ (8 * n))) y m)⦄
      (load n a) ⪯[ofStateRepr (FState.split bs)] (loadIn bs r n x) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro m hm
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, loadIn, wp_assert_bind, wp_zoom,
    wp_load] at hm
  obtain ⟨⟨hl, hP, hq⟩, hd, hs, hqa⟩ := hm
  obtain ⟨rfl, hf⟩ := hl hP
  have hr := InRegion.of_ok hf hd
  rw [hr.loadInt] at hs hqa
  rw [wp_load, Concretization.post_pi]
  refine ⟨hs, _, hq hd _ (PureRefinement.of_rel rfl), ?_⟩
  simp only [ofStateRepr_pred]
  cases r <;> exact hqa

@[distill] theorem RefSpec.store_storeIn {Q : Unit → Unit → DataMem → Prop} (n : Nat) (a v : BitVec 64)
    (r : Region) (x v' : BitVec 64) (P : Prop) :
    ⦃fun m => PureRefinement a (r, x) P (Located bs n) ∧ v ≐ v' ∧ P ∧
      (DmemOk bs a n r → Q () () (Mem.storeInt m a n v.toInt))⦄
      (store n a v) ⪯[ofStateRepr (FState.split bs)] (storeIn bs r n x v') ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro m hm
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, storeIn, wp_assert_bind, wp_zoom,
    wp_store] at hm
  obtain ⟨⟨hl, hv, hP, hq⟩, hd, hs, hqa⟩ := hm
  obtain ⟨rfl, hf⟩ := hl hP
  have hr := InRegion.of_ok hf hd
  have hv : v = v' := hv trivial
  subst hv
  rw [hr.loadInt] at hs
  rw [wp_store, Concretization.post_pi]
  refine ⟨hs, (), hq hd, ?_⟩
  simp only [ofStateRepr_pred, hr.split_storeInt]
  exact hqa

end

/-! ## Programs over `dmem` under a view of `dmem`

A concretization that reads `dmem` alone lifts each refinement of a program over the data memory
to the program run on `dmem` with `zoom`. -/

theorem Refinement.zoom_dmem {σa CV AV : Type} {view : DataMem → σa} {x : BlockM DataMem CV}
    {a : BlockM σa AV} {Q : CV → AV → FState → Prop} {E : (Int64 → Int64 → FState → Prop) × EStack⟨⟩}
    (P : FState → DataMem → Prop)
    (h : ∀ s, ⦃P s⦄ x ⪯[ofStateRepr view] a ⦃fun v w m => Q v w (s.set .dmem m);
      (fun l l' m => E.1 l l' (s.set .dmem m), estack⟨⟩)⦄) :
    ⦃fun s => P s s.dmem⦄ (zoom .dmem x) ⪯[ofStateRepr fun s : FState => view s.dmem] a ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
  have h' := wrp_transport (h s).le_wrp Qa Ea s.dmem
    (by simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]; exact hs)
  rw [wp_zoom]
  have hpost : ∀ {V W : Type} (R : V → W → DataMem → Prop) (Ra : W → σa → Prop),
      (ofStateRepr view).post R Ra = fun v m => ∃ av, R v av m ∧ Ra av (view m) := fun R Ra => by
    funext v m
    simp only [Concretization.post_pi, ofStateRepr_pred]
  simp only [EPostsConcretization.ePosts_cons, EPostsConcretization.ePosts_nil, hpost] at h'
  simp only [EPostsConcretization.ePosts_cons, EPostsConcretization.ePosts_nil,
    Concretization.post_pi, ofStateRepr_pred, FState.get, FState.set] at h' ⊢
  exact h'

/-! ## Forwarding

A load after a store at the same address of the same region takes the stored value, and a load moves
before a store that it does not overlap. -/

/-- The region `r` and the access of `n` bytes at `a` are apart from the region `r'` and the access of
`n'` bytes at `b`. -/
def Apart (r : Region) (a : BitVec 64) (n : Nat) (r' : Region) (b : BitVec 64) (n' : Nat) : Prop :=
  r ≠ r' ∨ Mem.Blocks.Disjoint [(b, n')] [(a, n)]

theorem Apart.of_sub {r : Region} {a b : BitVec 64} {n n' : Nat} (h₁ : n ≤ (b - a).toNat)
    (h₂ : n' ≤ (a - b).toNat) : Apart r a n r b n' :=
  Or.inr (Mem.Blocks.Disjoint.of_sub h₁ h₂)

@[grind .] theorem Apart.of_ne {r r' : Region} (h : r ≠ r') (a b : BitVec 64) (n n' : Nat) :
    Apart r a n r' b n' :=
  Or.inl h

grind_pattern Apart.of_sub => Apart r a n r b n'

theorem wp_bind_eq_of {σ α β : Type} {x x' : BlockM σ α} {k : α → BlockM σ β}
    {y : BlockM σ β} (h : ∀ Q E s, wp (x >>= k) Q E s = wp y Q E s) : (x >>= k) = y :=
  ExceptT.ext_wp_Demonic (fun Q E s hx => h Q E s ▸ hx) (fun Q E s hy => (h Q E s).symm ▸ hy)

theorem store_load_self {β : Type} (r : Region) (n : Nat) (a v : BitVec 64) (k : BitVec 64 → BlockM FState β)
    (hn : n ≤ 8) :
    (zoom r (store n a v) >>= fun _ => zoom r (load n a) >>= k)
      = (zoom r (store n a v) >>= fun _ => k ((v.setWidth (8 * n)).setWidth 64)) := by
  apply wp_bind_eq_of (x' := zoom r (store n a v))
  intro Q E s
  have hw : n ≤ 2 ^ 64 := by omega
  have hb : 8 * n ≤ 64 := by omega
  simp only [MonadicWP.wp_bind_eq, wp_zoom, wp_store, wp_load, FState.get_set, FState.set_set,
    Mem.loadInt_storeInt _ _ _ _ hw, Option.isSome_some, Option.get!_some, ofBytes_toBytes,
    Int.take_def, ofInt_emod_two_pow, true_and, ← setWidth_ofInt hb,
    ← BitVec.signExtend_eq_setWidth_of_le v hb, BitVec.signExtend]

theorem store_load_comm {β : Type} (r r' : Region) (n n' : Nat) (a v b : BitVec 64)
    (k : BitVec 64 → BlockM FState β) (h : Apart r a n r' b n') :
    (zoom r (store n a v) >>= fun _ => zoom r' (load n' b) >>= k)
      = (zoom r' (load n' b) >>= fun x => zoom r (store n a v) >>= fun _ => k x) := by
  apply wp_bind_eq_of (x' := zoom r (store n a v))
  intro Q E s
  simp only [MonadicWP.wp_bind_eq, wp_zoom, wp_store, wp_load, FState.set_get]
  rcases h with hr | hd
  · simp only [FState.get_set_of_ne _ hr, FState.get_set_of_ne _ (Ne.symm hr), FState.set_comm _ hr]
    exact propext ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩
  · cases r <;> cases r' <;>
      simp only [FState.get_set, FState.set_set, FState.get, FState.set,
        Mem.loadInt_storeInt_of_disjoint hd] <;>
      first
        | exact propext ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩
        | rfl

attribute [kraken_sym_simp] loadIn_frame storeIn_frame store_load_self store_load_comm

/-! ## Programs in `StateT FState Demonic`

The programs and specs above for the abstract monad `StateT FState Demonic`, which has no exception
layer. -/

namespace St

def zoom {α : Type} (r : Region) (x : StateT DataMem Demonic α) : StateT FState Demonic α :=
  fun s => (fun p => (p.1, s.set r p.2)) <$> x (s.get r)

theorem wp_zoom {α : Type} (r : Region) (x : StateT DataMem Demonic α) (Q : α → FState → Prop)
    (E : EStack⟨⟩) (s : FState) :
    wp (zoom r x) Q E s = wp x (fun v m => Q v (s.set r m)) E (s.get r) := by
  simp only [StateT.wp_apply_eq, StateT.run, zoom, Demonic.wp_map_eq]

noncomputable def loadIn (bs : List (BitVec 64 × Nat)) (r : Region) (n : Nat) (a : BitVec 64) :
    StateT FState Demonic (BitVec 64) := do
  StateT.assert fun (_ : FState) => DmemOk bs a n r
  zoom r (load n a)

noncomputable def storeIn (bs : List (BitVec 64 × Nat)) (r : Region) (n : Nat) (a v : BitVec 64) :
    StateT FState Demonic Unit := do
  StateT.assert fun (_ : FState) => DmemOk bs a n r
  zoom r (store n a v)

theorem loadIn_frame {bs : List (BitVec 64 × Nat)} {n : Nat} {a : BitVec 64} :
    loadIn bs .frame n a = zoom .frame (load n a) := by
  rw [loadIn, dmemOk_frame, assert_true_bind]

theorem storeIn_frame {bs : List (BitVec 64 × Nat)} {n : Nat} {a v : BitVec 64} :
    storeIn bs .frame n a v = zoom .frame (store n a v) := by
  rw [storeIn, dmemOk_frame, assert_true_bind]

attribute [kraken_sym_simp] loadIn_frame storeIn_frame

section
variable {bs : List (BitVec 64 × Nat)} {E : EStack⟨⟩}

@[distill] theorem RefSpec.load_loadIn {Q : BitVec 64 → BitVec 64 → DataMem → Prop} (n : Nat)
    (a : BitVec 64) (r : Region) (x : BitVec 64) (P : Prop) :
    ⦃fun m => PureRefinement a (r, x) P (Located bs n) ∧ P ∧
      (DmemOk bs a n r → ∀ y, BitVec.ofInt 64 ((Mem.loadInt m a n).get! % 2 ^ (8 * n)) ≐ y →
        Q (BitVec.ofInt 64 ((Mem.loadInt m a n).get! % 2 ^ (8 * n))) y m)⦄
      (load n a) ⪯[ofStateRepr (FState.split bs)] (loadIn bs r n x) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro m hm
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, loadIn, wp_assert_bind, wp_zoom,
    wp_load] at hm
  obtain ⟨⟨hl, hP, hq⟩, hd, hs, hqa⟩ := hm
  obtain ⟨rfl, hf⟩ := hl hP
  have hr := InRegion.of_ok hf hd
  rw [hr.loadInt] at hs hqa
  rw [wp_load, Concretization.post_pi]
  refine ⟨hs, _, hq hd _ (PureRefinement.of_rel rfl), ?_⟩
  simp only [ofStateRepr_pred]
  cases r <;> exact hqa

@[distill] theorem RefSpec.store_storeIn {Q : Unit → Unit → DataMem → Prop} (n : Nat) (a v : BitVec 64)
    (r : Region) (x v' : BitVec 64) (P : Prop) :
    ⦃fun m => PureRefinement a (r, x) P (Located bs n) ∧ v ≐ v' ∧ P ∧
      (DmemOk bs a n r → Q () () (Mem.storeInt m a n v.toInt))⦄
      (store n a v) ⪯[ofStateRepr (FState.split bs)] (storeIn bs r n x v') ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro m hm
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, storeIn, wp_assert_bind, wp_zoom,
    wp_store] at hm
  obtain ⟨⟨hl, hv, hP, hq⟩, hd, hs, hqa⟩ := hm
  obtain ⟨rfl, hf⟩ := hl hP
  have hr := InRegion.of_ok hf hd
  have hv : v = v' := hv trivial
  subst hv
  rw [hr.loadInt] at hs
  rw [wp_store, Concretization.post_pi]
  refine ⟨hs, (), hq hd, ?_⟩
  simp only [ofStateRepr_pred, hr.split_storeInt]
  exact hqa

end

theorem Refinement.zoom_dmem {σa CV AV : Type} {view : DataMem → σa} {x : StateT DataMem Demonic CV}
    {a : StateT σa Demonic AV} {Q : CV → AV → FState → Prop} {E : EStack⟨⟩}
    (P : FState → DataMem → Prop)
    (h : ∀ s, ⦃P s⦄ x ⪯[ofStateRepr view] a ⦃fun v w m => Q v w (s.set .dmem m); E⦄) :
    ⦃fun s => P s s.dmem⦄ (zoom .dmem x) ⪯[ofStateRepr fun s : FState => view s.dmem] a ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
  have h' := wrp_transport (h s).le_wrp Qa Ea s.dmem
    (by simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]; exact hs)
  rw [wp_zoom]
  have hpost : ∀ {V W : Type} (R : V → W → DataMem → Prop) (Ra : W → σa → Prop),
      (ofStateRepr view).post R Ra = fun v m => ∃ av, R v av m ∧ Ra av (view m) := fun R Ra => by
    funext v m
    simp only [Concretization.post_pi, ofStateRepr_pred]
  simp only [EPostsConcretization.ePosts_nil, hpost] at h'
  simp only [Concretization.post_pi, ofStateRepr_pred, FState.get, FState.set] at h' ⊢
  exact h'

end St

end Distillery.Kraken
