module

public import Distillery.Demonic.WP
public import Distillery.ExceptT

/-!
# `StateT σ Demonic` and `ExceptT κ (StateT σ Demonic)`

`StateT.assert g` continues if the state satisfies `g` and fails otherwise. `ExceptT.ext_wp_Demonic`
proves two programs of `ExceptT κ (StateT σ Demonic)` equal by their `wp`s.
-/

public section

open Std.WP Lean.Order

namespace Distillery

noncomputable def StateT.assert {σ : Type} (g : σ → Prop) : StateT σ Demonic PUnit := do
  Demonic.assert (g (← get))

@[simp] theorem StateT.wp_assert_eq {σ : Type} (g : σ → Prop) (Q : PUnit → σ → Prop) (E : EStack⟨⟩) (s : σ) :
    wp (StateT.assert g) Q E s = (g s ∧ Q () s) := by
  simp only [StateT.assert, StateT.wp_apply_eq, StateT.run_bind, StateT.run_get, liftM, monadLift,
    MonadLift.monadLift, StateT.run_lift, MonadicWP.wp_bind_eq, MonadicWP.wp_pure_eq,
    Demonic.wp_assert_eq]

@[spec] theorem StateT.Spec.assert {σ : Type} (g : σ → Prop) (Q : PUnit → σ → Prop) (E : EStack⟨⟩) :
    ⦃fun s => g s ∧ Q () s⦄ StateT.assert g ⦃Q; E⦄ :=
  ⟨fun s h => by rw [StateT.wp_assert_eq]; exact h⟩

theorem ExceptT.ext_wp_Demonic {κ σ α : Type} {x y : ExceptT κ (StateT σ Demonic) α}
    (h : ∀ (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) s, wp x Q E s → wp y Q E s)
    (h' : ∀ (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) s, wp y Q E s → wp x Q E s) :
    x = y := by
  have key : ∀ (u : ExceptT κ (StateT σ Demonic) α) s (P : Except κ α × σ → Prop),
      wp u (fun a st => P (.ok a, st)) (fun e st => P (.error e, st), estack⟨⟩) s = wp (u.run.run s) P estack⟨⟩ := by
    intro u s P
    rw [ExceptT.wp_run_eq]
    congr 1
    funext p
    rcases p with ⟨_ | _, _⟩ <;> rfl
  apply ExceptT.ext
  apply StateT.ext
  intro s
  refine Demonic.ext fun P _ => propext ⟨fun hx => ?_, fun hy => ?_⟩
  · rw [← key] at hx ⊢; exact h _ _ s hx
  · rw [← key] at hy ⊢; exact h' _ _ s hy

end Distillery
