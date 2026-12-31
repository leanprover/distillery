import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab
import Distillery.Tactic.Distill.Congr

/-!
# State operations under exception layers

The state operations run in `StateT S Demonic` below the layers `ExceptT` and `OptionT`. In `e1` and `o1`,
the abstract stack has the same layer. In `mx`, only the concrete stack has the layer, and the throw
becomes a return of `0`. In `e2`, the abstract stack has the inner one of two layers. The loop `lp`
returns from its body.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)

namespace Distillery.LiftedStateTest

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)

structure S where (x y : Nat)
noncomputable def e1 : ExceptT Nat (StateT S Demonic) Nat := do
  let s ← get
  if s.x < 3 then throw 1
  set { s with x := s.x + 1 }
  pure s.x

distill_def e1A : ExceptT Nat (StateT Nat Demonic) Nat from
  ⦃fun _ => True⦄ e1 ⪯[ofStateRepr S.x] e1A
    ⦃fun a b _ => PureRefinement a b True Eq; (fun a b _ => a = b, estack⟨⟩)⦄
  using [e1]

/--
info: def Distillery.LiftedStateTest.e1A : ExceptT Nat (StateT Nat Demonic) Nat :=
do
  let i ← get
  have __do_jp : PUnit → ExceptT Nat (StateT Nat Demonic) Nat := fun x => do
    set (i + 1)
    pure i
  if i < 3 then throw 1 else __do_jp PUnit.unit
-/
#guard_msgs in
#print e1A

noncomputable def lp : StateT S Demonic Nat := do
  repeat'
    let s ← get
    if s.x < 5 then return s.x
    set { s with x := s.x + 1 }
  return 0

distill_def lpA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ lp ⪯[ofStateRepr S.x] lpA
    ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [lp]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def Distillery.LiftedStateTest.lpA : StateT Nat Demonic Nat :=
do
  repeat'
    let i ← get
    if i < 5 then 
      return i
    else
      set (i + 1)
  pure 0
-/
#guard_msgs in
#print lpA

noncomputable def mx : ExceptT Nat (StateT S Demonic) Nat := do
  let s ← get
  if s.x < 3 then throw 1
  modify fun s => { s with x := s.x + 1 }
  pure s.x

distill_def mxA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ mx ⪯[ofStateRepr S.x] mxA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ b _ => b = 0, estack⟨⟩)⦄
  using [mx]

/--
info: def Distillery.LiftedStateTest.mxA : StateT Nat Demonic Nat :=
do
  let i ← get
  have __do_jp : PUnit → StateT Nat Demonic Nat := fun x => do
    modify fun a => a + 1
    pure i
  if i < 3 then pure 0 else __do_jp PUnit.unit
-/
#guard_msgs in
#print mxA

noncomputable def o1 : OptionT (StateT S Demonic) Nat := do
  let s ← get
  modify fun s => { s with x := s.x + 1 }
  pure s.x

distill_def o1A : OptionT (StateT Nat Demonic) Nat from
  ⦃fun _ => True⦄ o1 ⪯[ofStateRepr S.x] o1A
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ _ _ => True, estack⟨⟩)⦄
  using [o1]

/--
info: def Distillery.LiftedStateTest.o1A : OptionT (StateT Nat Demonic) Nat :=
do
  let i ← get
  modify fun a => a + 1
  pure i
-/
#guard_msgs in
#print o1A

noncomputable def e2 : ExceptT Nat (ExceptT Bool (StateT S Demonic)) Nat := do
  let s ← getThe S
  set { s with x := s.x + 1 }
  pure s.x

distill_def e2A : ExceptT Bool (StateT Nat Demonic) Nat from
  ⦃fun _ => True⦄ e2 ⪯[ofStateRepr S.x] e2A
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ _ _ => True, fun _ _ _ => True, estack⟨⟩)⦄
  using [e2]

/--
info: def Distillery.LiftedStateTest.e2A : ExceptT Bool (StateT Nat Demonic) Nat :=
do
  let i ← get
  set (i + 1)
  pure i
-/
#guard_msgs in
#print e2A

/-! ## A spec of the full stack

The spec `RefSpec.set_layer` has the default priority and comes before the lifting of `set`. -/

@[local distill] theorem RefSpec.set_layer {t : S} {Q : PUnit → PUnit → S → Prop}
    {E : EStack⟨Nat → Unit → S → Prop⟩} :
    ⦃fun s => ⌜t.x = s.x⌝ ⊓ Q () () t⦄ (set t : ExceptT Nat (StateT S Demonic) PUnit)
      ⪯[ofStateRepr S.x] (pure () : StateT Nat Demonic PUnit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => PartialOrder.rel_trans ?_
    (MonadicWP.le_wp_monadLift_ExceptT_apply (m := StateT S Demonic) (set t) _ _)⟩
  refine PartialOrder.rel_trans ?_ (Triple.le_wp (Spec.set_StateT (m := Demonic) t _))
  intro s h
  simp only [meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_prop_eq,
    Distillery.Concretization.ofStateRepr_pred, MonadicWP.wp_pure_eq] at h
  rw [Concretization.post_pi]
  exact ⟨(), h.1.2, by simpa [Distillery.Concretization.ofStateRepr_pred, h.1.1] using h.2⟩

noncomputable def stay : ExceptT Nat (StateT S Demonic) Unit := set (S.mk 1 1)

distill_def stayA : StateT Nat Demonic Unit from
  ⦃fun s => s.x = 1⦄ stay ⪯[ofStateRepr S.x] stayA
    ⦃fun _ _ _ => True; estack⟨fun _ _ _ => False⟩⦄
  using [stay] with finish

/-- info: def Distillery.LiftedStateTest.stayA : StateT Nat Demonic Unit :=
pure PUnit.unit -/
#guard_msgs in
#print stayA

end Distillery.LiftedStateTest
