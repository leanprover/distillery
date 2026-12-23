import Distillery.Demonic.StateT
import Distillery.Demonic
import Distillery.Tactic.Distill.Congr

/-!
# A toy block machine

The regression tests run `distill` on this machine instead of an instruction set. A block program is
a computation in `BlockM σ`: an exception is a jump to a label. The concrete state `CS` has one
register `r` and a zero flag `zf`. The abstract state is the register alone, so a flag that a later
step reads must become a value of the abstract program.

The steps are `modifyIf g f` (undefined behaviour unless `g`, then `f`), `branch c l` (jump to `l`
if `c`), and `peek c` (read `c` from the state). The concrete instructions are `decC` (decrement
`r`, set `zf`), `jnzC l` (jump if `zf` is clear) and `setC v`. `cells` runs a list of keyed cells in
order. Its rule `RefSpec.cells` asks for one refinement per cell, with the abstract cell `F k` of
the key `k`, and `distill` synthesizes the function `F`. The rule
`RefSpec.forIn_inv` relates a loop over `()` to an abstract loop whose value the invariant `R t a`
relates to the state `t`.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery.Blocks

inductive Lbl where
  | lbl (n : Nat)
  | exit
  deriving DecidableEq, Inhabited

abbrev BlockM (σ : Type) := ExceptT Lbl (StateT σ Demonic)

section
variable {σ : Type}

noncomputable def modifyIf (g : σ → Prop) (f : σ → σ) : BlockM σ Unit :=
  fun st => Demonic.assert (g st) >>= fun _ => pure (.ok (), f st)

def branch (c : σ → Bool) (l : Lbl) : BlockM σ Unit :=
  fun st => if c st then pure (.error l, st) else pure (.ok (), st)

def peek {β : Type} (c : σ → β) : BlockM σ β :=
  fun st => pure (.ok (c st), st)

variable (Qa : Unit → σ → Prop) (Ea : (Lbl → σ → Prop) × EStack⟨⟩) (st : σ)

theorem wp_modifyIf (g f) : wp (modifyIf g f) Qa Ea st = (g st ∧ Qa () (f st)) := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq, show (modifyIf g f).run.run st = modifyIf g f st from rfl]
  unfold modifyIf
  by_cases h : g st
  · rw [Demonic.assert_bind_of_pos h]
    simp only [MonadicWP.wp_pure_eq, h, true_and]
    rfl
  · rw [Demonic.assert_bind_of_neg h]
    simp only [Demonic.wp_fail_eq, bot_prop_eq, h, false_and]

theorem wp_branch (c l) : wp (branch c l) Qa Ea st = if c st then Ea.1 l st else Qa () st := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq, show (branch c l).run.run st = branch c l st from rfl]
  unfold branch
  split
  · simp only [MonadicWP.wp_pure_eq, *]
    rfl
  · simp only [MonadicWP.wp_pure_eq, *]
    rfl

theorem wp_peek {β : Type} {Qb : β → σ → Prop} (c : σ → β) : wp (peek c) Qb Ea st = Qb (c st) st := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq, show (peek c).run.run st = peek c st from rfl]
  simp only [peek, MonadicWP.wp_pure_eq]
  rfl

end

structure CS where
  r : BitVec 64
  zf : Bool

def view (s : CS) : BitVec 64 := s.r

@[distill_simp] theorem view_mk (r : BitVec 64) (zf : Bool) : view ⟨r, zf⟩ = r := rfl

noncomputable def decC : BlockM CS Unit := modifyIf (fun _ => True) fun s => ⟨s.r - 1, s.r - 1 == 0⟩
def jnzC (l : Nat) : BlockM CS Unit := branch (fun s => !s.zf) (.lbl l)
noncomputable def setC (v : BitVec 64) : BlockM CS Unit := modifyIf (fun _ => True) fun s => ⟨v, s.zf⟩

section
variable {Q : Unit → Unit → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}

@[distill] theorem RefSpec.decC {Qb : Unit → Bool → CS → Prop} :
    ⦃fun s => ∀ z, PureRefinement (s.r - 1 == 0) z True Eq → Qb () z ⟨s.r - 1, s.r - 1 == 0⟩⦄
      Blocks.decC ⪯[ofStateRepr view]
          (do
            let z ← peek fun (a : BitVec 64) => a - 1 == 0
            modifyIf (fun _ => True) (· - 1)
            pure z : BlockM (BitVec 64) Bool) ⦃Qb; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_bind_eq, wp_peek,
    wp_modifyIf, MonadicWP.wp_pure_eq] at hs
  obtain ⟨hk, -, hw⟩ := hs
  simp only [Blocks.decC, wp_modifyIf, true_and]
  rw [Concretization.post_pi]
  exact ⟨_, hk _ (PureRefinement.of_rel rfl), hw⟩

@[distill] theorem RefSpec.jnzC (l : Nat) (b : Bool) :
    ⦃fun s => PureRefinement (!s.zf) b True Eq ∧ (b = true → E.1 (.lbl l) (.lbl l) s) ∧
      (b = false → Q () () s)⦄
      (Blocks.jnzC l) ⪯[ofStateRepr view] (branch (fun _ => b) (.lbl l)) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_branch] at hs
  obtain ⟨⟨hb, hjmp, hfall⟩, hw⟩ := hs
  have hc : (!s.zf) = b := hb trivial
  simp only [Blocks.jnzC, wp_branch, hc]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [Concretization.post_pi]
    exact ⟨(), hfall rfl, hw⟩
  · simp only [↓reduceIte] at hw ⊢
    show (ofStateRepr view).post E.1 Ea.1 (.lbl l) s
    rw [Concretization.post_pi]
    exact ⟨.lbl l, hjmp rfl, hw⟩

@[distill] theorem RefSpec.setC (v : BitVec 64) :
    ⦃fun s => Q () () ⟨v, s.zf⟩⦄
      (Blocks.setC v) ⪯[ofStateRepr view] (modifyIf (fun _ => True) fun _ => v : BlockM (BitVec 64) Unit)
          ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_modifyIf, true_and] at hs
  simp only [Blocks.setC, wp_modifyIf, true_and]
  rw [Concretization.post_pi]
  exact ⟨(), hs.1, hs.2⟩

end

@[distill_pure low] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl

@[expose, spec_invariant_type] def LoopInv (σ β : Type) := σ → β → Prop

theorem RefSpec.forIn_inv {β : Type} (R : LoopInv CS β) (b₀ : β)
    {fc : Unit → Unit → BlockM CS (ForInStep Unit)} {fa : Unit → β → BlockM (BitVec 64) (ForInStep β)}
    {Q : Unit → β → CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    (hbody : ∀ a, ⦃fun t => R t a⦄ (fc () ()) ⪯[ofStateRepr view] (fa () a)
      ⦃fun rc ra t => match rc with
        | .yield _ => ∃ a', R t a' ∧ ra = .yield a'
        | .done _ => ∃ a', Q () a' t ∧ ra = .done a'; E⦄) :
    ⦃fun t => R t b₀⦄ (forIn FixLoop.mk () fc) ⪯[ofStateRepr view] (forIn FixLoop.mk b₀ fa) ⦃Q; E⦄ := by
  haveI : Nonempty β := ⟨b₀⟩
  refine Refinement.forIn_fixLoop (fun _ a t => R t a) fun _ a =>
    ⟨PartialOrder.rel_trans (hbody a).le_wrp (wrp_mono_post fun rc ra t h => ?_)⟩
  cases rc <;> cases ra <;> obtain ⟨_, h, he⟩ := h <;> cases he <;> exact h

@[distill_pure] distill_congr abs_not (!· : Bool → Bool)

/-! ## Cells -/

def cells {σ κ : Type} (tbl : List (κ × BlockM σ Unit)) : BlockM σ Unit := tbl.forM fun kc => kc.2

def cellsAt {σ κ : Type} (F : κ → BlockM σ Unit) (ks : List κ) : BlockM σ Unit := ks.forM F

theorem forall_mem_cons_intro {α : Type _} {a : α} {l : List α} {p : α → Prop} (h₁ : p a)
    (h₂ : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  List.forall_mem_cons.mpr ⟨h₁, h₂⟩

theorem forall_mem_nil_intro {α : Type _} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  List.forall_mem_nil p

-- The run unrolls the membership premise of `RefSpec.cells` one cell at a time.
attribute [distill_rintro] forall_mem_cons_intro forall_mem_nil_intro

@[distill] theorem RefSpec.cells {κ : Type} {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    (ctbl : List (κ × BlockM CS Unit)) {F : κ → BlockM (BitVec 64) Unit}
    (h : ∀ kc ∈ ctbl, ⦃I⦄ kc.2 ⪯[ofStateRepr view] (F kc.1) ⦃fun _ _ => I; E⦄) :
    ⦃I⦄ (Blocks.cells ctbl) ⪯[ofStateRepr view] (cellsAt F (ctbl.map Prod.fst)) ⦃fun _ _ => I; E⦄ := by
  induction ctbl with
  | nil => exact Refinement.pure_pure PartialOrder.rel_refl
  | cons kc rest ih =>
    simp only [Blocks.cells, cellsAt, List.map_cons] at ih ⊢
    exact Refinement.bind (h kc List.mem_cons_self) fun _ _ =>
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)

end Distillery.Blocks
