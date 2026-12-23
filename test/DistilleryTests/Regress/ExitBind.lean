import Distillery

/-!
# Bind over a concrete-only exception layer

The concrete program `prog` runs in `ExceptT Nat Id`, and the abstract program runs in `Id`. The
exception layer `Nat` is an exit layer: the relation `fun ec av => av = ec` returns the thrown value
as the abstract value. `RefSpec.bind` needs `PostFree E` for the relation `E`, and the exit layer has
that instance only for the relation `⊥`, so the engine passes over `RefSpec.bind` and applies
`RefSpec.bind_exit`. The first program
of the bind runs under the relation `⊥` at the exit layer.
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

end Distillery.ExitBind
