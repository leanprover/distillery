/-!
# The `tryCatch` laws of `ExceptT`

In `ExceptT κ m` for a lawful monad `m`, five laws and the monad laws determine `tryCatch`: a
handler applies to a `throw` (`tryCatch_throw`), passes a `pure` (`tryCatch_pure`), composes with an
inner handler (`tryCatch_tryCatch`) and moves into the continuation of a lifted computation
(`tryCatch_lift_bind`), and a `throw` discards its continuation (`throw_bind`).
`monotone_tryCatch` lets `partial_fixpoint` define a loop that recurses in a handler.
-/

open Lean.Order

namespace Distillery.ExceptT

section
variable {κ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

theorem tryCatch_throw (l : κ) (h : κ → ExceptT κ m α) : tryCatch (throw l : ExceptT κ m α) h = h l := by
  apply ExceptT.ext
  simp [ExceptT.run_tryCatch]

theorem throw_bind (l : κ) (k : α → ExceptT κ m β) : ((throw l : ExceptT κ m α) >>= k) = throw l := by
  apply ExceptT.ext
  simp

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

end Distillery.ExceptT
