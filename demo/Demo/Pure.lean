import Demo.Regs

/-!
# The state as values

The last layer of a chain relates a program in `StateT σ Demonic` to a program in `Demonic` under
`Concretization.dropState`: the abstract program has no state, and its values carry the state of
the concrete program. The return relation `fun _ av t => t ≐ av` relates the final state `t` to the
returned value `av`.

`RefSpec.modify_bind_dropState` turns `modify f >>= k` at the state `t` into
`have o := f t; set o >>= k`. The value solver abstracts `f t` to an abstract value `w`, and the
abstract program binds it by `have o := w`. `RefSpec.set_bind_dropState` continues with `k ()` on
the state `o`, with no abstract step.

The value rules `abs_getElem!`, `abs_addNat`, `abs_subNat`, `abs_divNat`, `abs_set!`,
`abs_blt`, `abs_leNat`, `abs_toInt`, `abs_ltInt`, `abs_leInt` and `abs_some`
abstract the array reads, the index arithmetic, the comparisons and the array updates of the array
programs.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.Kraken

@[distill_pure] distill_congr abs_getElem! getElem!
@[distill_pure] distill_congr abs_addNat (· + · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_subNat (· - · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_set! Array.set!
@[distill_pure] distill_congr abs_blt Nat.blt
@[distill_pure] distill_congr abs_leNat (· ≤ · : Nat → Nat → Prop)
@[distill_pure] distill_congr abs_divNat (· / · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_toInt (BitVec.toInt · : BitVec 64 → Int)
@[distill_pure] distill_congr abs_ltInt (· < · : Int → Int → Prop)
@[distill_pure] distill_congr abs_leInt (· ≤ · : Int → Int → Prop)
@[distill_pure] distill_congr abs_some (Option.some · : Nat → Option Nat)

section
variable {σ : Type} {E : EStack⟨⟩}

theorem wp_set {α : Type} (s : σ) (k : PUnit → StateT σ Demonic α) (Q : α → σ → Prop) (t : σ) :
    wp (set s >>= k) Q E t = wp (k ()) Q E s := by
  rw [MonadicWP.wp_bind_eq]
  simp only [StateT.wp_apply_eq, set, MonadStateOf.set, StateT.set, StateT.run, MonadicWP.wp_pure_eq]

@[distill high] theorem RefSpec.set_bind_dropState {CV AV : Type} {s : σ}
    {k : PUnit → StateT σ Demonic CV} {a : Demonic AV} {Q : CV → AV → σ → Prop} :
    ⦃fun _ => wrp Concretization.dropState (k ()) a Q E s⦄
      (set s >>= k) ⪯[Concretization.dropState] a ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] at ht
  obtain ⟨hk, hw⟩ := ht
  rw [wp_set]
  exact wrp_transport (P := wrp Concretization.dropState (k ()) a Q E) PartialOrder.rel_refl Qa Ea
    s (by simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred]; exact ⟨hk, hw⟩)

@[distill high] theorem RefSpec.modify_bind_dropState {CV AV : Type} {f : σ → σ}
    {k : PUnit → StateT σ Demonic CV} {a : Demonic AV} {Q : CV → AV → σ → Prop} :
    ⦃fun t => wrp Concretization.dropState (have o := f t; set o >>= k) a Q E t⦄
      (modify f >>= k) ⪯[Concretization.dropState] a ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] at ht
  obtain ⟨hk, hw⟩ := ht
  have h := wrp_transport (P := wrp Concretization.dropState (set (f t) >>= k) a Q E)
    PartialOrder.rel_refl Qa Ea t
    (by simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred]; exact ⟨hk, hw⟩)
  rw [wp_set] at h
  rw [MonadicWP.wp_bind_eq, St.wp_modify]
  exact h

end

end Distillery.Kraken
