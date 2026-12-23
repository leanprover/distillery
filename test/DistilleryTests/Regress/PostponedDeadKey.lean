import DistilleryTests.Setup.Blocks

/-!
# A dead goal at a postponed hole

`cellsWhen c` runs the cell of a key `k` if `c k` holds. The rule `wrp_cellsWhen` asks for one
refinement per cell under the premise `c k = true`, with the abstract cell `F k`. The cells of `kd`
have the keys `0`, `1` and `2`, and `c` is `fun k => k != 0`. The goal of the key `0` has the
premise `(0 != 0) = true`. The simplification of its hypotheses closes it, and `recordVacuous`
records the dead goal `⊤ ⊑ wrp … (?F 0) …`. The goals of the keys `1` and `2` postpone the hole
`?F`. The driver runs no dead goal whose holes are assigned or postponed, so `?F` keeps the two keys
of the live goals: `?F := fun a => if a = 1 then ?G₁ else ?G₂`.

The test pins the deviation "synthesis holes in their context" (`D5`) of `dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.PostponedDeadKey

def cellsWhen {σ κ : Type} (c : κ → Bool) (tbl : List (κ × BlockM σ Unit)) : BlockM σ Unit :=
  tbl.forM fun kc => if c kc.1 then kc.2 else pure ()

def cellsAtWhen {σ κ : Type} (c : κ → Bool) (F : κ → BlockM σ Unit) (ks : List κ) :
    BlockM σ Unit :=
  ks.forM fun k => if c k then F k else pure ()

theorem wrp_cellsWhen {κ : Type} {I : CS → Prop} {E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩}
    (c : κ → Bool) (ctbl : List (κ × BlockM CS Unit)) {F : κ → BlockM (BitVec 64) Unit}
    (h : ∀ kc ∈ ctbl, c kc.1 = true →
      I ⊑ wrp (ofStateRepr view) kc.2 (F kc.1) (fun _ _ => I) E) :
    I ⊑ wrp (ofStateRepr view) (cellsWhen c ctbl) (cellsAtWhen c F (ctbl.map Prod.fst))
      (fun _ _ => I) E := by
  induction ctbl with
  | nil => exact wrp_pure (Q := fun _ _ => I) () ()
  | cons kc rest ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [cellsWhen, cellsAtWhen, List.map_cons] at ih' ⊢
    simp only [List.forM]
    cases hc : c kc.1
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ih'
    · simp only [↓reduceIte]
      refine PartialOrder.rel_trans ?_ RefSpec.bind.le_wrp
      exact PartialOrder.rel_trans (h kc List.mem_cons_self hc) (wrp_mono_post fun _ _ => ih')

distill_def kd : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ (cellsWhen (fun k => k != 0) [(0, setC 4), (1, setC 5), (2, setC 6)])
    ⪯[ofStateRepr view] kd ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  using [wrp_cellsWhen (I := fun _ => True)] with finish

/--
info: def Distillery.Blocks.PostponedDeadKey.kd : BlockM (BitVec 64) Unit :=
cellsAtWhen (fun k => k != 0)
  (fun a => if a = 1 then modifyIf (fun x => True) fun x => 5 else modifyIf (fun x => True) fun x => 6)
  (List.map Prod.fst [(0, setC 4), (1, setC 5), (2, setC 6)])
-/
#guard_msgs in
#print kd

end Distillery.Blocks.PostponedDeadKey
