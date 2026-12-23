import Distillery.Tactic.Distill.Frontend
import Distillery.Demonic.RefSpec
import Distillery.Demonic.StateT
import Std.Tactic.Do

open Std.WP Lean.Order Distillery Distillery.Concretization

set_option experimental.vcgen true

/-!
# A `distill` goal and a `vcgen` goal in one run

The concrete program writes a local with `setL` and reads it back with `getL`. The stutter spec of
`setL` leaves a `vcgen` goal for the write, which the `@[spec]` theorem `setL_spec` decomposes, and
the read spec synthesizes the abstract `pure m`. The test pins the deviation "one worklist for `wrp`
and `wp` goals" of `dev/vcgen-fork.md`.
-/

namespace ForkTracer

structure St where
  locals : String → Option Nat
  heap : Nat

abbrev M := StateT St Demonic

def getL (x : String) : M Nat := fun s =>
  match s.locals x with
  | some v => pure (v, s)
  | none => Demonic.fail

def setL (x : String) (v : Nat) : M Unit := fun s =>
  pure ((), { s with locals := fun y => if y = x then some v else s.locals y })

@[spec] theorem getL_spec (x : String) (post : Nat → St → Prop) :
    ⦃fun s => match s.locals x with | some v => post v s | none => False⦄ getL x ⦃post⦄ := by
  refine ⟨fun s h => ?_⟩
  simp only [StateT.wp_apply_eq, StateT.run]
  unfold getL
  split <;> simp_all [MonadicWP.wp_pure_eq]

@[spec] theorem setL_spec (x : String) (v : Nat) (post : Unit → St → Prop) :
    ⦃fun s => post () { s with locals := fun y => if y = x then some v else s.locals y }⦄
      setL x v ⦃post⦄ := by
  refine ⟨fun s h => ?_⟩
  simp only [StateT.wp_apply_eq, StateT.run, setL, MonadicWP.wp_pure_eq]
  exact h

@[distill high] theorem setL_stutter {β AV : Type} (x : String) (v : Nat) (k : Unit → M β)
    (a : StateT Nat Demonic AV) (Q : β → AV → St → Prop) (E : EStack⟨⟩) :
    (fun s => wp (setL x v) (fun u s' => s'.heap = s.heap ∧
        wrp (ofStateRepr St.heap) (k u) a Q E s') E s)
      ⊑ wrp (ofStateRepr St.heap) (setL x v >>= k) a Q E :=
  Refinement.le_wrp (Refinement.stutter (R := fun u => wrp (ofStateRepr St.heap) (k u) a Q E)
    (fun X => ⟨fun s hs => by
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
      refine WP.wp_mono (x := setL x v) (fun u s' h => ?_) PartialOrder.rel_refl s hs.1
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨h.2, h.1 ▸ hs.2⟩⟩)
    fun _ => ⟨PartialOrder.rel_refl⟩)

@[distill] theorem getL_read (x : String) (av : Nat) (Q : Nat → Nat → St → Prop)
    (E : EStack⟨⟩) :
    (fun s => wp (getL x) (fun v s' => s'.heap = s.heap ∧ Q v av s') E s)
      ⊑ wrp (ofStateRepr St.heap) (getL x) (pure av : StateT Nat Demonic Nat) Q E :=
  Refinement.le_wrp (Refinement.stutter_pure fun X => ⟨fun s hs => by
    simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
    refine WP.wp_mono (x := getL x) (fun v s' h => ?_) PartialOrder.rel_refl s hs.1
    simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
    exact ⟨h.2, h.1 ▸ hs.2⟩⟩)

/-- The engine synthesizes `pure m`: the stutter spec takes `setL`, and the read spec takes
`getL`. -/
def synth (m : Nat) : { a : StateT Nat Demonic Nat //
    ⦃(⊤ : St → Prop)⦄ (setL "n" m >>= fun _ => getL "n") ⪯[ofStateRepr St.heap] a
      ⦃fun cv av => ⌜cv = av⌝⦄ } := by
  apply Subtype.mk
  distill

example (m : Nat) : (synth m).1 = pure m := rfl

/-- With the abstract program given, the same engine checks the refinement. -/
example (m : Nat) :
    ⦃(⊤ : St → Prop)⦄ (setL "n" m >>= fun _ => getL "n") ⪯[ofStateRepr St.heap]
      (pure m : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill

/-- Reads the heap of the concrete state. -/
def getH : M Nat := fun s => pure (s.heap, s)

@[spec] theorem getH_spec (post : Nat → St → Prop) : ⦃fun s => post s.heap s⦄ getH ⦃post⦄ :=
  ⟨fun s h => by simpa [StateT.wp_apply_eq, StateT.run, getH, MonadicWP.wp_pure_eq] using h⟩

@[distill] theorem getH_read (av : Nat) (Q : Nat → Nat → St → Prop) (E : EStack⟨⟩) :
    (fun s => wp getH (fun v s' => s'.heap = s.heap ∧ Q v av s') E s)
      ⊑ wrp (ofStateRepr St.heap) getH (pure av : StateT Nat Demonic Nat) Q E :=
  Refinement.le_wrp (Refinement.stutter_pure fun X => ⟨fun s hs => by
    simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
    refine WP.wp_mono (x := getH) (fun v s' h => ?_) PartialOrder.rel_refl s hs.1
    simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
    exact ⟨h.2, h.1 ▸ hs.2⟩⟩)

/-- The only abstract value for `getH` is the concrete `s.heap`, so the synthesized program would
mention the concrete state, and the final scope check fails. -/
example : True := by
  fail_if_success
    have : ∃ a : StateT Nat Demonic Nat,
        ⦃(⊤ : St → Prop)⦄ getH ⪯[ofStateRepr St.heap] a ⦃fun cv av => ⌜cv = av⌝⦄ := by
      apply Exists.intro
      distill
  trivial

end ForkTracer
