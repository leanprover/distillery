module

public import Distillery.Demonic.Basic
public import Distillery.WPCont
public import Init.Internal.Order.MonadTail

/-!
# The flat order of `Demonic`

`Demonic α` carries the flat order with `fail` at the bottom. A loop that runs forever denotes
`fail`, so its `wp` is `⊥`. Bind is monotone in this order (`MonoBind Demonic`), and the order
satisfies `WPCont`, so fixpoint induction applies to loops in `Demonic` and in the monads over it.
-/

public section

open Std.WP Lean.Order

namespace Distillery

instance {α : Type} : PartialOrder (Demonic α) :=
  inferInstanceAs (PartialOrder (FlatOrder (Demonic.fail : Demonic α)))
instance {α : Type} : CCPO (Demonic α) := inferInstanceAs (CCPO (FlatOrder (Demonic.fail : Demonic α)))

theorem Demonic.eq_of_le {α : Type} {x y : Demonic α} (h : x ⊑ y) (hx : x ≠ Demonic.fail) : x = y := by
  cases h with
  | bot => exact absurd rfl hx
  | refl => rfl

theorem Demonic.bind_congr {α β : Type} {x : Demonic α} {f₁ f₂ : α → Demonic β}
    (h : wp x (fun a => f₁ a = f₂ a) estack⟨⟩) : (x >>= f₁) = (x >>= f₂) :=
  Demonic.ext fun _ _ => by
    simp only [Demonic.wp_bind_eq]
    exact propext ⟨fun h₁ => WP.wp_mono_post (x := x) (fun _ ⟨he, hq⟩ => he ▸ hq) (x.meet h h₁),
     fun h₂ => WP.wp_mono_post (x := x) (fun _ ⟨he, hq⟩ => he ▸ hq) (x.meet h h₂)⟩

theorem Demonic.bind_of_fail {α β : Type} {x : Demonic α} {f : α → Demonic β}
    (h : ¬wp x (fun a => f a ≠ Demonic.fail) estack⟨⟩) : (x >>= f) = Demonic.fail :=
  Demonic.ext fun Q _ => by
    simp only [Demonic.wp_bind_eq, Demonic.wp_fail_eq, bot_prop_eq]
    exact propext ⟨fun hw => h (WP.wp_mono_post (x := x) (fun a ha hf => by
      rw [hf, Demonic.wp_fail_eq, bot_prop_eq] at ha; exact ha) hw), False.elim⟩

instance : MonoBind Demonic where
  bind_mono_left h := by
    cases h
    · rw [Demonic.fail_bind]
      exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {_ _ a f₁ f₂} h := by
    open Classical in
    by_cases hab : wp a (fun x => f₁ x ≠ Demonic.fail) estack⟨⟩
    · rw [Demonic.bind_congr (WP.wp_mono_post (x := a) (fun x hx => Demonic.eq_of_le (h x) hx) hab)]
    · rw [Demonic.bind_of_fail hab]
      exact FlatOrder.rel.bot

instance : MonadTail Demonic where
  instCCPO _ := inferInstance
  bind_mono_right h := MonoBind.bind_mono_right h

instance {α : Type} : WPCont (Demonic α) where
  wp_csup_le {ch} hch Q E {R} h := admissible_iff.mp (admissible_flatOrder (b := (Demonic.fail : Demonic α))
    (fun u => wp (show Demonic α from u) Q E → R) (fun h => by simp only [Demonic.wp_fail_eq, bot_prop_eq] at h)) ch hch h

theorem admissible_wp_imp {ε σ α : Type} (Q : α → σ → Prop) (E : (ε → σ → Prop) × EStack⟨⟩)
    (s : σ) (R : Prop) : admissible fun u : ExceptT ε (StateT σ Demonic) α => wp u Q E s → R := by
  refine admissible_iff.mpr fun ch hch hall hw => ?_
  obtain ⟨u, hu, hwu⟩ := WPCont.wp_csup_le (Prog := ExceptT ε (StateT σ Demonic) α) hch Q E
    (R := fun s => ∃ u, ch u ∧ wp u Q E s) (fun u hu s hwu => ⟨u, hu, hwu⟩) s hw
  exact hall u hu hwu

end Distillery
