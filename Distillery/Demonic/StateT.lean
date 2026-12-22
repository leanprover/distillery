module

public import Distillery.Demonic.Basic

/-!
# `wp` lemmas for `StateT σ Demonic`

`bind` pointwise in the state, `get`, and `StateT.assert g`,
which continues if the state satisfies `g` and fails otherwise. For `ExceptT κ (StateT σ Demonic)`,
`ExceptT.wp_run_eq` states `wp` by the run of a program, `ExceptT.wp_throw` and
`ExceptT.wp_tryCatch` compute `throw` and `tryCatch`, and `ExceptT.ext_wp` proves two programs equal
by their `wp`s.
-/

public section

open Std.WP Lean.Order

namespace Distillery

theorem wp_bind_StateT {σ α β} (x : StateT σ Demonic α) (f : α → StateT σ Demonic β)
    (Q : β → σ → Prop) (E : EStack⟨⟩) (s : σ) :
    wp (x >>= f) Q E s = wp x (fun a s' => wp (f a) Q E s') E s := by
  simp only [StateT.wp_apply_eq, StateT.run_bind, Demonic.wp_bind_eq]

noncomputable def StateT.assert {σ : Type} (g : σ → Prop) : StateT σ Demonic PUnit := do
  Demonic.assert (g (← get))

@[simp] theorem StateT.wp_assert_eq {σ : Type} (g : σ → Prop) (Q : PUnit → σ → Prop) (E : EStack⟨⟩) (s : σ) :
    wp (StateT.assert g) Q E s = (g s ∧ Q () s) := by
  simp only [StateT.assert, StateT.wp_apply_eq, StateT.run_bind, StateT.run_get, liftM, monadLift,
    MonadLift.monadLift, StateT.run_lift, Demonic.wp_bind_eq, Demonic.wp_pure_eq, Demonic.wp_assert_eq]

@[spec] theorem StateT.Spec.assert {σ : Type} (g : σ → Prop) (Q : PUnit → σ → Prop) (E : EStack⟨⟩) :
    ⦃fun s => g s ∧ Q () s⦄ StateT.assert g ⦃Q; E⦄ :=
  ⟨fun s h => by rw [StateT.wp_assert_eq]; exact h⟩

theorem ExceptT.wp_monadLift_StateT_Demonic {ε σ α : Type} (x : StateT σ Demonic α) (Q : α → σ → Prop)
    (E : (ε → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp (monadLift x : ExceptT ε (StateT σ Demonic) α) Q E s = wp x Q E.2 s := by
  simp only [ExceptT.wp_apply_eq, StateT.wp_apply_eq, monadLift, MonadLift.monadLift,
    ExceptT.run_lift, StateT.run_map, Demonic.wp_map_eq]
  rfl

namespace ExceptT

section
variable {κ σ α : Type}

/-- The postcondition of a run of a program, on the pair of its result and its state. -/
def runPost (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) : Except κ α × σ → Prop
  | (.ok a, s') => Q a s'
  | (.error e, s') => E.1 e s'

theorem wp_run_eq (x : ExceptT κ (StateT σ Demonic) α) (Q : α → σ → Prop)
    (E : (κ → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp x Q E s = wp (x.run.run s) (runPost Q E) E.2 := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq]
  congr 1
  funext p
  rcases p with ⟨_ | _, _⟩ <;> rfl

theorem wp_and {x : ExceptT κ (StateT σ Demonic) α} {Q₁ Q₂ : α → σ → Prop}
    {E₁ E₂ : (κ → σ → Prop) × EStack⟨⟩} {s : σ} (h₁ : wp x Q₁ E₁ s) (h₂ : wp x Q₂ E₂ s) :
    wp x (fun a s' => Q₁ a s' ∧ Q₂ a s') (fun l s' => E₁.1 l s' ∧ E₂.1 l s', E₁.2) s := by
  rw [wp_run_eq] at h₁ h₂ ⊢
  refine WP.wp_mono_post (x := x.run.run s) (fun r hr => ?_) ((x.run.run s).meet h₁ h₂)
  rcases r with ⟨_ | _, _⟩ <;> exact hr

theorem wp_throw (l : κ) (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp (throw l : ExceptT κ (StateT σ Demonic) α) Q E s = E.1 l s := by
  rw [wp_run_eq, ExceptT.run_throw, StateT.run_pure, Demonic.wp_pure_eq]
  rfl

theorem wp_tryCatch (x : ExceptT κ (StateT σ Demonic) α) (h : κ → ExceptT κ (StateT σ Demonic) α)
    (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp (tryCatch x h) Q E s = wp x Q (fun l => wp (h l) Q E, E.2) s := by
  rw [wp_run_eq, wp_run_eq, ExceptT.run_tryCatch, StateT.run_bind, Demonic.wp_bind_eq]
  congr 1
  funext p
  rcases p with ⟨l | a, s'⟩
  · exact (wp_run_eq (h l) Q E s').symm
  · exact (congrArg (wp · (runPost Q E) E.2) (StateT.run_pure _ s')).trans
      (Demonic.wp_pure_eq _ _ _)

theorem ext_wp {x y : ExceptT κ (StateT σ Demonic) α}
    (h : ∀ (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) s, wp x Q E s → wp y Q E s)
    (h' : ∀ (Q : α → σ → Prop) (E : (κ → σ → Prop) × EStack⟨⟩) s, wp y Q E s → wp x Q E s) :
    x = y := by
  have key : ∀ (u : ExceptT κ (StateT σ Demonic) α) s (P : Except κ α × σ → Prop),
      wp u (fun a st => P (.ok a, st)) (fun e st => P (.error e, st), estack⟨⟩) s = wp (u.run.run s) P estack⟨⟩ := by
    intro u s P
    rw [wp_run_eq]
    congr 1
    funext p
    rcases p with ⟨_ | _, _⟩ <;> rfl
  apply ExceptT.ext
  apply StateT.ext
  intro s
  refine Demonic.ext fun P _ => propext ⟨fun hx => ?_, fun hy => ?_⟩
  · rw [← key] at hx ⊢; exact h _ _ s hx
  · rw [← key] at hy ⊢; exact h' _ _ s hy

end

end ExceptT

end Distillery
