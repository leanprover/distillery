import Distillery.Refinement.WhileLoop

/-!
# While-loop refinement: a worked example

A sanity check for `Refinement.whileLoop_lockstep` (`Distillery.Refinement.WhileLoop`): a countdown loop
refines itself. `Refinement.transport` then moves the abstract specification of the countdown to
the concrete countdown.
-/

open Std.WP Lean.Order Distillery

/-- Counts the state down to `0`. -/
noncomputable def countdown : StateT Nat Demonic Unit := do
  while' (0 < (← get) : Bool) do modify (· - 1)

/-- A countdown loop refines itself: the guards agree, and the body refines itself. -/
theorem countdown_refines : ⦃(⊤ : Nat → Prop)⦄ countdown
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)] countdown ⦃fun _ _ => ⊤⦄ := by
  apply Refinement.whileLoop_lockstep
  · intro as cs h; subst h; rfl
  · exact (refines_relEq_self _ _).mono_post fun _ _ => le_top _

/-- A loop that never terminates refines itself. -/
example : ⦃(⊤ : Nat → Prop)⦄
    (do while' Function.const Nat true (← get) do modify id : StateT Nat Demonic Unit)
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)]
    (do while' Function.const Nat true (← get) do modify id : StateT Nat Demonic Unit)
    ⦃fun _ _ => ⊤⦄ := by
  apply Refinement.whileLoop_lockstep
  · intro as cs h; subst h; rfl
  · exact (refines_relEq_self _ _).mono_post fun _ _ => le_top _

theorem countdown_spec : Triple countdown (⊤ : Nat → Prop) (fun _ n => n = 0) ⊥ := by
  refine ⟨fun n _ => ?_⟩
  induction n with
  | zero => rw [countdown, wp_while_get_eq]; rfl
  | succ n ih =>
    rw [countdown, wp_while_get_eq, ite_eq_left (by simp)]
    exact ih (by simp)

/-- The abstract specification transports to the concrete countdown. -/
example : Triple countdown (⊤ : Nat → Prop) (fun _ n => n = 0) ⊥ := by
  have h := countdown_refines.transport countdown_spec
  refine ⟨fun n _ => ?_⟩
  have hn := h.le_wp n (by simp [Concretization.ofStateRel_pred])
  rw [Concretization.ofStateRel_post_top] at hn
  refine WP.wp_monotone (x := countdown) ?_ ?_ n hn
  · rintro _ cs ⟨_, as, rfl, h0⟩
    exact h0
  · exact PartialOrder.rel_refl
