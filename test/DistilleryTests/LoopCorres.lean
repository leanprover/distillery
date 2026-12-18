import Distillery.Refinement.WhileLoop

/-!
# While-loop refinement: a worked example

A sanity check for `RefSpec.forIn_fixLoop_lockstep` and `Refinement.whileLoop_lockstep`
(`Distillery.Refinement.WhileLoop`). A countdown loop with the `Prop` condition `0 < (← get)`
refines itself, and so does the countdown with a `Bool` condition. A loop over a counter value
refines itself under the relation `Eq` on loop values. `Refinement.transport` then moves the
abstract specification of the countdown to the concrete countdown. The `apply` steps run under the
default heartbeat bound.
-/

open Std.WP Lean.Order Distillery

/-- Counts the state down to `0`. -/
noncomputable def countdown : StateT Nat Demonic Unit := do
  while' 0 < (← get) do modify (· - 1)

theorem countdown_refines : ⦃(⊤ : Nat → Prop)⦄ countdown
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)] countdown ⦃fun _ _ => ⊤⦄ := by
  apply Refinement.whileLoop_lockstep
  · intro cs as h; subst h; rfl
  · exact ⟨(refines_relEq_self _ _).le_wrp_of_post fun _ _ => le_top _⟩

example : ⦃(⊤ : Nat → Prop)⦄
    (do while' (0 < (← get) : Bool) do modify (· - 1) : StateT Nat Demonic Unit)
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)]
    (do while' (0 < (← get) : Bool) do modify (· - 1) : StateT Nat Demonic Unit)
    ⦃fun _ _ => ⊤⦄ := by
  apply Refinement.whileLoop_lockstep
  · intro cs as h; subst h; rfl
  · exact ⟨(refines_relEq_self _ _).le_wrp_of_post fun _ _ => le_top _⟩

/-- A loop that never terminates refines itself. -/
example : ⦃(⊤ : Nat → Prop)⦄
    (do while' Function.const Nat true (← get) do modify id : StateT Nat Demonic Unit)
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)]
    (do while' Function.const Nat true (← get) do modify id : StateT Nat Demonic Unit)
    ⦃fun _ _ => ⊤⦄ := by
  apply Refinement.whileLoop_lockstep
  · intro cs as h; subst h; rfl
  · exact ⟨(refines_relEq_self _ _).le_wrp_of_post fun _ _ => le_top _⟩

/-- A loop over a counter value `i` refines itself, with `Eq` on the loop values. -/
example (n : Nat) : ⦃(⌜0 = 0⌝ : Nat → Prop)⦄
    (forIn FixLoop.mk 0 fun _ i =>
      if i < n then pure (.yield (i + 1)) else pure (.done i) : StateT Nat Demonic Nat)
    ⪯[Concretization.ofStateRel (Eq : Nat → Nat → Prop)]
    (forIn FixLoop.mk 0 fun _ i =>
      if i < n then pure (.yield (i + 1)) else pure (.done i) : StateT Nat Demonic Nat)
    ⦃fun bc ba => ⌜bc = ba⌝⦄ := by
  refine ⟨RefSpec.forIn_fixLoop_lockstep (fun _ X => Concretization.ofStateRel_pred_iSup _ X)
    (fun bc ba => ⌜bc = ba⌝) fun bc ba => ?_⟩
  refine (Refinement.of_prop fun h => ?_).le_wrp
  subst h
  exact Refinement.ite (Refinement.pure_pure (CompleteLattice.le_ofProp _ _ rfl))
    (Refinement.pure_pure (CompleteLattice.le_ofProp _ _ rfl))

theorem countdown_spec : Triple countdown (⊤ : Nat → Prop) (fun _ n => n = 0) ⊥ := by
  refine ⟨fun n _ => ?_⟩
  induction n with
  | zero => rw [countdown, FixLoop.wp_forIn_bind_eq]; rfl
  | succ n ih =>
    rw [countdown, FixLoop.wp_forIn_bind_eq]
    simp only [MonadicWP.wp_bind_eq, MonadicWP.wp_get_MonadState_apply_eq, StateT.wp_get_eq,
      Nat.zero_lt_succ, ↓reduceIte]
    exact ih (by simp)

/-- The abstract specification transports to the concrete countdown. -/
example : Triple countdown (⊤ : Nat → Prop) (fun _ n => n = 0) ⊥ := by
  have h := countdown_refines.transport countdown_spec
  refine ⟨fun n _ => ?_⟩
  have hn := h.le_wp n (by simp [Concretization.ofStateRel_pred])
  rw [Concretization.ofStateRel_post_top] at hn
  refine WP.wp_mono (x := countdown) ?_ ?_ n hn
  · rintro _ cs ⟨_, as, rfl, h0⟩
    exact h0
  · exact PartialOrder.rel_refl
