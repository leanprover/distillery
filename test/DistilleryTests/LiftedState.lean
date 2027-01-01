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
open Distillery.Concretization (ofStateRepr ofStateReprT)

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

/-! ## Two states -/

structure T where (b : Nat) (c : Bool)

noncomputable def two : StateT S (StateT T Demonic) Nat := do
  let s ← getThe S
  let t ← getThe T
  set { s with x := s.x + t.b }
  modifyThe T fun t => { t with b := t.b + 1 }
  pure t.b
distill_def twoA : StateT Nat (StateT Nat Demonic) Nat from
  ⦃fun _ _ => True⦄ two ⪯[ofStateReprT S.x (ofStateRepr T.b)] twoA
    ⦃fun a b _ _ => PureRefinement a b True Eq⦄
  using [two]

/--
info: def Distillery.LiftedStateTest.twoA : StateT Nat (StateT Nat Demonic) Nat :=
do
  let i ← get
  let i_1 ← get
  set (i + i_1)
  do
    let i ← get
    set (i + 1)
    pure PUnit.unit
  pure i_1
-/
#guard_msgs in
#print twoA

/-! ## `modifyGet` -/

noncomputable def mg : StateT S Demonic Nat := do
  let n ← modifyGet fun s => (s.x, { s with x := s.x + 1 })
  pure (n + n)
distill_def mgA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ mg ⪯[ofStateRepr S.x] mgA ⦃fun a b _ => PureRefinement a b True Eq⦄
  using [mg]

/--
info: def Distillery.LiftedStateTest.mgA : StateT Nat Demonic Nat :=
do
  let i ←
    do
      let i ← get
      set (i + 1)
      pure i
  pure (i + i)
-/
#guard_msgs in
#print mgA

noncomputable def mgE : ExceptT Nat (StateT S Demonic) Nat := do
  let n ← modifyGet fun s => (s.x, { s with x := s.x + 1 })
  if n < 3 then throw n
  pure (n + n)
distill_def mgEA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ mgE ⪯[ofStateRepr S.x] mgEA
   ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [mgE]

/--
info: def Distillery.LiftedStateTest.mgEA : StateT Nat Demonic Nat :=
do
  let i ←
    do
      let i ← get
      set (i + 1)
      pure i
  have __do_jp : PUnit → StateT Nat Demonic Nat := fun x => pure (i + i)
  if i < 3 then pure i else __do_jp PUnit.unit
-/
#guard_msgs in
#print mgEA

/-! ## `ReaderT` -/

noncomputable def rd : ReaderT S (StateT T Demonic) Nat := do
  let r ← read
  let t ← get
  set { t with b := t.b + r.x }
  pure (← readThe S).x
distill_def rdA : ReaderT Nat (StateT Nat Demonic) Nat from
  ⦃fun _ _ => True⦄ rd ⪯[ofStateReprT S.x (ofStateRepr T.b)] rdA
    ⦃fun a b _ _ => PureRefinement a b True Eq⦄
  using [rd]

/--
info: def Distillery.LiftedStateTest.rdA : ReaderT Nat (StateT Nat Demonic) Nat :=
do
  let i ← read
  let i_1 ← get
  set (i_1 + i)
  let i ← read
  pure i
-/
#guard_msgs in
#print rdA

noncomputable def rdE : ExceptT Nat (ReaderT S Demonic) Nat := do
  let r ← read
  if r.x < 3 then throw r.x
  pure r.x
distill_def rdEA : ExceptT Nat (ReaderT Nat Demonic) Nat from
  ⦃fun _ => True⦄ rdE ⪯[ofStateRepr S.x] rdEA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun e b _ => PureRefinement e b True Eq, estack⟨⟩)⦄
  using [rdE]

/--
info: def Distillery.LiftedStateTest.rdEA : ExceptT Nat (ReaderT Nat Demonic) Nat :=
do
  let i ← read
  have __do_jp : PUnit → ExceptT Nat (ReaderT Nat Demonic) Nat := fun x => pure i
  if i < 3 then throw i else __do_jp PUnit.unit
-/
#guard_msgs in
#print rdEA

/-! ## `OptionT` as an exit layer -/

noncomputable def ox : OptionT (StateT S Demonic) Nat := do
  let s ← get
  modify fun s => { s with x := s.x + 1 }
  pure s.x
distill_def oxA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ ox ⪯[ofStateRepr S.x] oxA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ b _ => b = 0, estack⟨⟩)⦄
  using [ox]

/--
info: def Distillery.LiftedStateTest.oxA : StateT Nat Demonic Nat :=
do
  let i ← get
  modify fun a => a + 1
  pure i
-/
#guard_msgs in
#print oxA

noncomputable def oxf : OptionT (StateT S Demonic) Nat := do
  let s ← get
  if s.x < 3 then failure
  pure s.x
distill_def oxfA : StateT Nat Demonic Nat from
  ⦃fun _ => True⦄ oxf ⪯[ofStateRepr S.x] oxfA
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ b _ => b = 0, estack⟨⟩)⦄
  using [oxf]

/--
info: def Distillery.LiftedStateTest.oxfA : StateT Nat Demonic Nat :=
do
  let i ← get
  have __do_jp : PUnit → StateT Nat Demonic Nat := fun x => pure i
  if i < 3 then pure 0 else __do_jp PUnit.unit
-/
#guard_msgs in
#print oxfA

distill_def oxfB : OptionT (StateT Nat Demonic) Nat from
  ⦃fun _ => True⦄ oxf ⪯[ofStateRepr S.x] oxfB
    ⦃fun a b _ => PureRefinement a b True Eq; (fun _ _ _ => True, estack⟨⟩)⦄
  using [oxf]

/--
info: def Distillery.LiftedStateTest.oxfB : OptionT (StateT Nat Demonic) Nat :=
do
  let i ← get
  have __do_jp : PUnit → OptionT (StateT Nat Demonic) Nat := fun x => pure i
  if i < 3 then failure else __do_jp PUnit.unit
-/
#guard_msgs in
#print oxfB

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
