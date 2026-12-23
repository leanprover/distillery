module

public import Std.WP

/-!
# The `tryCatch` laws of `ExceptT`

In `ExceptT κ m` for a lawful monad `m`, five laws and the monad laws determine `tryCatch`: a
handler applies to a `throw` (`tryCatch_throw`), passes a `pure` (`tryCatch_pure`), composes with an
inner handler (`tryCatch_tryCatch`) and moves into the continuation of a lifted computation
(`tryCatch_lift_bind`), and a `throw` discards its continuation (core's `ExceptT.bind_throw`).
`monotone_tryCatch` lets `partial_fixpoint` define a loop that recurses in a handler.

For a base monad `m` whose `wp` distributes over `pure` and `bind`, `wp_throw_ExceptT_eq`,
`wp_tryCatch_ExceptT_eq` and `wp_monadLift_ExceptT_eq` compute the `wp` of `throw`, `tryCatch` and a
lift. `ExceptT.wp_run_eq` states the `wp` of a program in `ExceptT κ (StateT σ m)` by its run.
-/

public section

open Std.WP Lean.Order

namespace Distillery.ExceptT

section
variable {κ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

theorem tryCatch_throw (l : κ) (h : κ → ExceptT κ m α) : tryCatch (throw l : ExceptT κ m α) h = h l := by
  apply ExceptT.ext
  simp [ExceptT.run_tryCatch]

theorem tryCatch_pure (a : α) (h : κ → ExceptT κ m α) : tryCatch (pure a) h = pure a := by
  apply ExceptT.ext
  simp [ExceptT.run_tryCatch]

theorem tryCatch_tryCatch (x : ExceptT κ m α) (h₁ h₂ : κ → ExceptT κ m α) :
    tryCatch (tryCatch x h₁) h₂ = tryCatch x (fun l => tryCatch (h₁ l) h₂) := by
  apply ExceptT.ext
  simp only [ExceptT.run_tryCatch, bind_assoc]
  congr
  funext r
  cases r <;> simp

theorem tryCatch_lift_bind (x : m α) (k : α → ExceptT κ m β) (h : κ → ExceptT κ m β) :
    tryCatch (ExceptT.lift x >>= k) h = ExceptT.lift x >>= fun a => tryCatch (k a) h := by
  apply ExceptT.ext
  simp [ExceptT.run_tryCatch, ExceptT.run_bind]

end

@[partial_fixpoint_monotone]
theorem monotone_tryCatch {κ α : Type} {m : Type → Type} [Monad m] [∀ α, PartialOrder (m α)] [MonoBind m]
    {γ : Sort _} [PartialOrder γ] (x : ExceptT κ m α) (h : γ → κ → ExceptT κ m α) (hmono : monotone h) :
    monotone fun g => tryCatch x (h g) :=
  fun _ _ hg => MonoBind.bind_mono_right (m := m) fun
    | .ok _ => PartialOrder.rel_refl
    | .error l => hmono _ _ hg l

section
variable {κ σ α : Type} {m : Type → Type} {Pred EPosts : Type} [PartialOrder Pred]
  [PartialOrder EPosts] [MonadicWP m Pred EPosts]

/-- The postcondition of a run of a program, on the pair of its result and its state. -/
@[expose] def runPost (Q : α → σ → Pred) (E : (κ → σ → Pred) × EPosts) : Except κ α × σ → Pred
  | (.ok a, s') => Q a s'
  | (.error e, s') => E.1 e s'

theorem wp_run_eq (x : ExceptT κ (StateT σ m) α) (Q : α → σ → Pred) (E : (κ → σ → Pred) × EPosts)
    (s : σ) : wp x Q E s = wp (x.run.run s) (runPost Q E) E.2 := by
  rw [ExceptT.wp_apply_eq, StateT.wp_apply_eq]
  congr 1
  funext p
  rcases p with ⟨_ | _, _⟩ <;> rfl

end

end Distillery.ExceptT

namespace Distillery

section
variable {κ α : Type} {m : Type → Type} {Pred EPosts : Type} [PartialOrder Pred]
  [PartialOrder EPosts] [Monad m] [MonadicWP m Pred EPosts] [MonadicWP.IsDistrib m]

theorem wp_throw_ExceptT_eq (l : κ) (Q : α → Pred) (E : (κ → Pred) × EPosts) :
    wp (throw l : ExceptT κ m α) Q E = E.1 l := by
  rw [ExceptT.wp_apply_eq, ExceptT.run_throw, MonadicWP.wp_pure_eq]
  rfl

theorem wp_tryCatch_ExceptT_eq [LawfulMonad m] (x : ExceptT κ m α) (h : κ → ExceptT κ m α)
    (Q : α → Pred) (E : (κ → Pred) × EPosts) :
    wp (tryCatch x h) Q E = wp x Q (fun l => wp (h l) Q E, E.2) := by
  rw [ExceptT.wp_apply_eq, ExceptT.wp_apply_eq, ExceptT.run_tryCatch, MonadicWP.wp_bind_eq]
  congr 1
  funext r
  rcases r with l | a
  · exact (ExceptT.wp_apply_eq (h l) Q E).symm
  · exact MonadicWP.wp_pure_eq _ _ _

theorem wp_monadLift_ExceptT_eq [LawfulMonad m] (x : m α) (Q : α → Pred) (E : (κ → Pred) × EPosts) :
    wp (monadLift x : ExceptT κ m α) Q E = wp x Q E.2 := by
  rw [ExceptT.wp_apply_eq]
  show wp (Except.ok <$> x) _ _ = _
  rw [map_eq_pure_bind, MonadicWP.wp_bind_eq]
  simp only [MonadicWP.wp_pure_eq]
  rfl

end

end Distillery
