import Distillery

/-!
# Bind over a concrete-only exception layer

The concrete program `prog` runs in `ExceptT Nat Id`, and the abstract program runs in `Id`. The
exception layer `Nat` is an exit layer: the relation `fun ec av => av = ec` returns the thrown value
as the abstract value. `RefSpec.bind` needs `PostFree E` for the relation `E`, and the exit layer has
that instance only for the relation `⊥`, so the engine passes over `RefSpec.bind` and applies
`RefSpec.bind_exit`. The first program
of the bind runs under the relation `⊥` at the exit layer.

The last example shows that the law of `RefSpec.bind` fails at the exit layer, also when both
programs return `Nat`. The program `throw 0` refines `pure 1` under the relation `fun _ av => av = 1`.
The bind `throw 0 >>= pure` then exits with `0`, and `pure 1 >>= fun _ => pure 2` returns `2`, which
the relation does not relate to `0`.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.ExitBind

def throwC : ExceptT Nat Id Int := throw 7

@[local distill] theorem wrp_throwC {Q : Int → Int → Prop} {E : (Nat → Int → Prop) × EStack⟨⟩} :
    E.1 7 7 ⊑ wrp Concretization.id throwC (pure 7 : Id Int) Q E := by
  refine wrp_intro fun Qa Ea h => ?_
  simp only [meet_prop_eq_and, Concretization.id_pred, MonadicWP.wp_pure_eq] at h
  refine MonadicWP.le_wp_throw_ExceptT_apply (m := Id) (α := Int) 7 ?_
  show Concretization.id.post E.1 Qa 7
  rw [Concretization.post_prop]
  exact ⟨7, h.1, h.2⟩

def stepC : ExceptT Nat Id Unit := pure ()

@[local distill] theorem wrp_stepC {Q : Unit → Unit → Prop} {E : (Nat → Unit → Prop) × EStack⟨⟩} :
    Q () () ⊑ wrp Concretization.id stepC (pure () : Id Unit) Q E :=
  wrp_pure (CM := ExceptT Nat Id) () ()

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

example : ¬ ∀ (c₂ : Nat → ExceptT Nat Id Nat) (a₂ : Nat → Id Nat),
    wrp Concretization.id (throw 0 : ExceptT Nat Id Nat) (pure 1 : Id Nat)
        (fun cv av => wrp Concretization.id (c₂ cv) (a₂ av) (fun _ _ => True)
          (fun (_ : Nat) (av : Nat) => av = 1, estack⟨⟩))
        (fun (_ : Nat) (av : Nat) => av = 1, estack⟨⟩) ⊑
      wrp Concretization.id ((throw 0 : ExceptT Nat Id Nat) >>= c₂) ((pure 1 : Id Nat) >>= a₂)
        (fun _ _ => True) (fun (_ : Nat) (av : Nat) => av = 1, estack⟨⟩) := by
  intro h
  have hpre : wrp Concretization.id (throw 0 : ExceptT Nat Id Nat) (pure 1 : Id Nat)
      (fun cv av => wrp Concretization.id ((pure : Nat → ExceptT Nat Id Nat) cv)
        ((fun _ => pure 2 : Nat → Id Nat) av) (fun _ _ => True)
        (fun (_ : Nat) (av : Nat) => av = 1, estack⟨⟩))
      (fun (_ : Nat) (av : Nat) => av = 1, estack⟨⟩) := by
    refine wrp_intro (P := True) (fun Qa Ea hq => ?_) trivial
    simp only [meet_prop_eq_and, Concretization.id_pred, MonadicWP.wp_pure_eq] at hq
    refine MonadicWP.le_wp_throw_ExceptT_apply (m := Id) (α := Nat) 0 ?_
    show Concretization.id.post _ Qa 0
    rw [Concretization.post_prop]
    exact ⟨1, rfl, hq.2⟩
  have hc := wrp_transport (P := True) (fun _ => h _ _ hpre) (· = 2) estack⟨⟩
  simp only [meet_prop_eq_and, Concretization.id_pred, MonadicWP.wp_bind_eq,
    MonadicWP.wp_pure_eq] at hc
  have hw := hc ⟨trivial, trivial⟩
  have hthrow : ∀ (Qc : Nat → Prop) (Ec : (Nat → Prop) × EStack⟨⟩),
      wp (throw 0 : ExceptT Nat Id Nat) Qc Ec ⊑ Ec.1 0 := fun Qc Ec =>
    PartialOrder.rel_of_eq (MonadicWP.wp_pure_eq (m := Id) (Except.error 0) (pushExcept Qc Ec.1) Ec.2)
  have hw' := hthrow _ _ hw
  rw [EPostsConcretization.ePosts_cons_exit] at hw'
  obtain ⟨av, h1, h2⟩ := (Concretization.post_prop _ _ _ _).mp hw'
  simp only [Concretization.id_pred] at h1 h2
  omega

end Distillery.ExitBind
