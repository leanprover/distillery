import Distillery

/-!
# Bind over a concrete-only exception layer

The concrete program `prog` runs in `ExceptT Nat Id`, and the abstract program runs in `Id`. The
exception layer `Nat` is an exit layer: the relation `fun ec av => av = ec` returns the thrown value
as the abstract value. In `stepC >>= k`, the exits of `stepC` relate to no value of `pure ()`, so
`RefSpec.bind` relates `stepC` and `pure ()` under the relation `⊥` at the exit layer. The class
`EPostsConcretization.OnBind` computes this relation from the exception stacks.

The exit layer can occur under `>=>` (`kleisliA`) and below a layer that both programs have
(`alignedA`). `RefSpec.throw_bind_exit` relates `throw e >>= k` to a value (`earlyA`).
-/

open Std.WP Lean.Order Distillery

namespace Distillery.ExitBind

def throwC : ExceptT Nat Id Int := throw 7

@[local distill] theorem RefSpec.throwC {Q : Int → Int → Prop} {E : (Nat → Int → Prop) × EStack⟨⟩} :
    ⦃E.1 7 7⦄ ExitBind.throwC ⪯[Concretization.id] (pure 7 : Id Int) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea h => ?_⟩
  simp only [meet_prop_eq_and, Concretization.id_pred, MonadicWP.wp_pure_eq] at h
  refine MonadicWP.le_wp_throw_ExceptT_apply (m := Id) (α := Int) 7 ?_
  show Concretization.id.post E.1 Qa 7
  rw [Concretization.post_prop]
  exact ⟨7, h.1, h.2⟩

def stepC : ExceptT Nat Id Unit := pure ()

@[local distill] theorem RefSpec.stepC {Q : Unit → Unit → Prop} {E : (Nat → Unit → Prop) × EStack⟨⟩} :
    ⦃Q () ()⦄ ExitBind.stepC ⪯[Concretization.id] (pure () : Id Unit) ⦃Q; E⦄ :=
  Refinement.pure_pure (CM := ExceptT Nat Id) PartialOrder.rel_refl

noncomputable def prog : ExceptT Nat Id Int := do
  stepC
  throwC

distill_def progA : Id Int from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progA ⦃fun _ _ => False; (fun (ec : Nat) (av : Int) => av = ec, estack⟨⟩)⦄
  using [prog] with finish

/--
info: def Distillery.ExitBind.progA : Id Int :=
do
  pure PUnit.unit
  pure 7
-/
#guard_msgs in
#print progA

noncomputable def kleisliP : ExceptT Nat Id Int :=
  ((fun _ : Unit => stepC) >=> fun _ => throwC) ()

distill_def kleisliA : Id Int from
  ⦃(⊤ : Prop)⦄ kleisliP ⪯[Concretization.id] kleisliA ⦃fun _ _ => False; (fun (ec : Nat) (av : Int) => av = ec, estack⟨⟩)⦄
  using [kleisliP] with finish

/--
info: def Distillery.ExitBind.kleisliA : Id Int :=
do
  pure PUnit.unit
  pure 7
-/
#guard_msgs in
#print kleisliA

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)

noncomputable def alignedP (b : Bool) : ExceptT String (ExceptT Nat Id) Unit := do
  let x ← if b then throw "f" else pure 3
  if x = 3 then throw "g"

distill_def alignedA (b : Bool) : ExceptT String Id Unit from
  ⦃True⦄ (alignedP b) ⪯[Concretization.id] alignedA
    ⦃fun _ _ => True; (fun a b => a = b, fun (_ : Nat) (_ : Unit) => False, estack⟨⟩)⦄
  using [alignedP] with finish

/--
info: def Distillery.ExitBind.alignedA : Bool → ExceptT String Id Unit :=
fun b =>
  have __do_jp := fun x => if x = 3 then throw "g" else pure PUnit.unit;
  if b = true then throw "f"
  else do
    let _ ← pure 3
    __do_jp 3
-/
#guard_msgs in
#print alignedA

noncomputable def earlyP (b : Bool) : ExceptT Nat Id Nat := do
  let x ← if b then throw 3 else pure 4
  pure x

distill_def earlyA (b : Bool) : Id Nat from
  ⦃True⦄ (earlyP b) ⪯[Concretization.id] earlyA
    ⦃fun a b => PureRefinement a b True Eq; (fun (ec : Nat) (av : Nat) => av = ec, estack⟨⟩)⦄
  using [earlyP] with finish

/--
info: def Distillery.ExitBind.earlyA : Bool → Id Nat :=
fun b =>
  have __do_jp := fun x => pure x;
  if b = true then pure 3
  else do
    let _ ← pure 4
    __do_jp 4
-/
#guard_msgs in
#print earlyA

end Distillery.ExitBind
