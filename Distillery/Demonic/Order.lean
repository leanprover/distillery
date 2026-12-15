import Distillery.Demonic
import Distillery.WPCont

/-!
# The flat order of `Demonic`

`Demonic α` carries the flat order with `abort` at the bottom. A loop that runs forever denotes
`abort`, so its `wp` is `⊥`. Bind is monotone in this order (`MonoBind Demonic`), and the order
satisfies `WPCont`, so fixpoint induction applies to loops in `Demonic` and in the monads over it.
-/

open Std.WP Lean.Order Distillery

instance {α : Type} : PartialOrder (Demonic α) :=
  inferInstanceAs (PartialOrder (FlatOrder (Demonic.abort : Demonic α)))
instance {α : Type} : CCPO (Demonic α) := inferInstanceAs (CCPO (FlatOrder (Demonic.abort : Demonic α)))

theorem Demonic.eq_of_le {α : Type} {x y : Demonic α} (h : x ⊑ y) (hx : x ≠ Demonic.abort) : x = y := by
  cases h with
  | bot => exact absurd rfl hx
  | refl => rfl

theorem Demonic.bind_congr {α β : Type} {x : Demonic α} {f₁ f₂ : α → Demonic β}
    (h : x.wpD fun a => f₁ a = f₂ a) : (x >>= f₁) = (x >>= f₂) :=
  Demonic.ext (funext fun _ => by
    simp only [Demonic.wpD_bind]
    exact propext ⟨fun h₁ => x.mono (fun _ ⟨he, hq⟩ => he ▸ hq) (x.meet h h₁),
     fun h₂ => x.mono (fun _ ⟨he, hq⟩ => he ▸ hq) (x.meet h h₂)⟩)

theorem Demonic.bind_of_abort {α β : Type} {x : Demonic α} {f : α → Demonic β}
    (h : ¬x.wpD fun a => f a ≠ Demonic.abort) : (x >>= f) = Demonic.abort :=
  Demonic.ext (funext fun Q => by
    simp only [Demonic.wpD_bind]
    exact propext ⟨fun hw => h (x.mono (fun a ha hf => by rw [hf] at ha; exact ha) hw), False.elim⟩)

instance : MonoBind Demonic where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {_ _ a f₁ f₂} h := by
    open Classical in
    by_cases hab : a.wpD fun x => f₁ x ≠ Demonic.abort
    · rw [Demonic.bind_congr (a.mono (fun x hx => Demonic.eq_of_le (h x) hx) hab)]
    · rw [Demonic.bind_of_abort hab]
      exact FlatOrder.rel.bot

instance {α : Type} : WPCont (Demonic α) where
  wp_csup {ch} hch Q E := admissible_flatOrder (b := (Demonic.abort : Demonic α))
    (fun u => wp (show Demonic α from u) Q E → iSup fun x : {x // ch x} => wp x.1 Q E)
    (fun h => h.elim)
    ch hch fun x hx h => by
      rw [iSup_prop_eq_exists]
      exact ⟨⟨x, hx⟩, h⟩
