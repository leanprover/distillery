module

public import Distillery.Demonic.Basic
import all Distillery.Demonic.Basic
public import Distillery.WPCont
public import Init.Internal.Order.MonadTail

/-!
# The weakest preconditions of `Demonic`

A program `x : Demonic α` is its weakest precondition: `wp x = x.1`. The `wp` of a bind is the
`wp` of the first program with the `wp` of the continuation as its postcondition
(`MonadicWP.IsDistrib Demonic`), and each `wp` preserves conjunctions of postconditions
(`WP.IsConjunctive x`). Programs are equal if their `wp`s are equal (`Demonic.ext`). The lemmas
`wp_fail_eq`, `wp_select_eq`, `wp_assert_eq` and the others compute the `wp` of each primitive.

`Demonic α` carries the flat order with `fail` at the bottom. A loop that runs forever denotes
`fail`, so its `wp` is `⊥`. Bind is monotone in this order (`MonoBind Demonic`), and the order
satisfies `WPCont`, so fixpoint induction applies to loops in `Demonic` and in the monads over it.
-/

public section

open Std.WP Lean.Order

namespace Distillery

namespace Demonic

instance {α : Type} : WP (Demonic α) α Prop EStack⟨⟩ where
  trans x := x.1

instance {α : Type} (x : Demonic α) : WP.IsConjunctive x := x.2

private theorem meet_fun_eq {α : Type} (Q Q' : α → Prop) : (Q ⊓ Q') = fun a => Q a ∧ Q' a :=
  funext fun a => by rw [meet_apply, meet_prop_eq_and]

theorem meet {α : Type} (x : Demonic α) {Q Q' : α → Prop} {E : EStack⟨⟩} (h₁ : wp x Q E)
    (h₂ : wp x Q' E) : wp x (fun a => Q a ∧ Q' a) E := by
  have h := x.2.meet_apply_le Q Q' E E (by rw [meet_prop_eq_and]; exact ⟨h₁, h₂⟩)
  rwa [meet_fun_eq] at h

@[ext] theorem ext {α : Type} {x y : Demonic α} (h : ∀ Q E, wp x Q E = wp y Q E) : x = y :=
  Subtype.ext (PredTrans.ext h)

@[simp] theorem wp_pure_eq {α : Type} (a : α) (Q : α → Prop) (E : EStack⟨⟩) :
    wp (pure a : Demonic α) Q E = Q a := PredTrans.apply_Pure_pure a Q E

theorem wp_bind_eq {α β : Type} (x : Demonic α) (f : α → Demonic β) (post : β → Prop) (epost : EStack⟨⟩) :
    wp (x >>= f) post epost = wp x (fun a => wp (f a) post epost) epost :=
  PredTrans.apply_Bind_bind x.1 (fun a => (f a).1) post epost

instance : LawfulMonad Demonic := LawfulMonad.mk'
  (id_map := fun x => Demonic.ext fun Q E => by
    show wp (x >>= fun a => pure (id a)) Q E = _
    simp only [wp_bind_eq, wp_pure_eq, id_eq])
  (pure_bind := fun _ _ => Demonic.ext fun _ _ => by rw [wp_bind_eq, wp_pure_eq])
  (bind_assoc := fun _ _ _ => Demonic.ext fun _ _ => by simp only [wp_bind_eq])

instance : MonadicWP Demonic Prop EStack⟨⟩ where
  toWP _ := inferInstance

instance : MonadicWP.IsDistrib Demonic where
  trans_pure _ := rfl
  trans_bind _ _ := rfl

@[simp] theorem wp_map_eq {α β : Type} (f : α → β) (x : Demonic α) (Q : β → Prop) (E : EStack⟨⟩) :
    wp (f <$> x) Q E = wp x (fun a => Q (f a)) E := by
  rw [map_eq_pure_bind, wp_bind_eq]
  simp only [wp_pure_eq]

@[simp] theorem wp_selectFilter {α : Type} (F : (α → Prop) → Prop) (h₁ h₂) (Q : α → Prop)
    (E : EStack⟨⟩) : wp (selectFilter F h₁ h₂) Q E = F Q :=
  congrFun (congrFun PredTrans.apply_mk Q) E

@[simp, grind =] theorem wp_select_eq {α : Type} (p : α → Prop) (Q : α → Prop) (E : EStack⟨⟩) :
    wp (select p) Q E = ∀ a, p a → Q a :=
  wp_selectFilter _ _ _ Q E

@[simp, grind =] theorem wp_fail_eq {α : Type} (Q : α → Prop) (E : EStack⟨⟩) :
    wp (fail : Demonic α) Q E = ⊥ := by
  rw [bot_prop_eq]
  exact wp_selectFilter _ _ _ Q E

@[simp, grind =] theorem wp_magic_eq {α : Type} (Q : α → Prop) (E : EStack⟨⟩) :
    wp (magic : Demonic α) Q E = True :=
  (wp_select_eq _ Q E).trans (propext ⟨fun _ => trivial, fun _ _ h => h.elim⟩)

@[simp, grind =] theorem wp_unknown_eq {α : Type} (Q : α → Prop) (E : EStack⟨⟩) :
    wp (unknown : Demonic α) Q E = ∀ a, Q a :=
  (wp_select_eq _ Q E).trans (propext ⟨fun h a => h a trivial, fun h a _ => h a⟩)

@[simp, grind =] theorem wp_assert_eq (g : Prop) (Q : Unit → Prop) (E : EStack⟨⟩) :
    wp (assert g) Q E = (g ∧ Q ()) :=
  wp_selectFilter _ _ _ Q E

@[simp, grind =] theorem wp_assume_eq (g : Prop) (Q : Unit → Prop) (E : EStack⟨⟩) :
    wp (assume g) Q E = (g → Q ()) :=
  (wp_select_eq _ Q E).trans (propext ⟨fun h hg => h () hg, fun h _ hg => h hg⟩)

theorem assert_of_pos {g : Prop} (h : g) : assert g = pure () :=
  Demonic.ext fun _ _ => by
    rw [wp_assert_eq, wp_pure_eq]
    exact propext ⟨And.right, fun hq => ⟨h, hq⟩⟩

theorem assert_of_neg {g : Prop} (h : ¬g) : assert g = fail :=
  Demonic.ext fun _ _ => by
    rw [wp_assert_eq, wp_fail_eq, bot_prop_eq]
    exact propext ⟨fun hq => h hq.1, False.elim⟩

@[simp] theorem assert_true : assert True = pure () := assert_of_pos trivial

theorem assert_and {g₁ g₂ : Prop} : assert (g₁ ∧ g₂) = (assert g₁ >>= fun _ => assert g₂) :=
  Demonic.ext fun _ _ => by
    rw [wp_bind_eq, wp_assert_eq, wp_assert_eq, wp_assert_eq]
    exact propext and_assoc

theorem assume_of_pos {g : Prop} (h : g) : assume g = pure () :=
  Demonic.ext fun _ _ => by
    rw [wp_assume_eq, wp_pure_eq]
    exact propext ⟨fun hq => hq h, fun hq _ => hq⟩

theorem assume_of_neg {g : Prop} (h : ¬g) : assume g = magic :=
  Demonic.ext fun _ _ => by
    rw [wp_assume_eq, wp_magic_eq]
    exact propext ⟨fun _ => trivial, fun _ hg => (h hg).elim⟩

theorem select_eq_pure {α : Type} (a : α) : select (· = a) = pure a :=
  Demonic.ext fun _ _ => by
    rw [wp_select_eq, wp_pure_eq]
    exact propext ⟨fun h => h a rfl, fun h _ he => he ▸ h⟩

theorem fail_bind {α β : Type} (f : α → Demonic β) : (fail >>= f) = fail :=
  Demonic.ext fun _ _ => by simp only [wp_bind_eq, wp_fail_eq]

theorem assert_bind_of_pos {α : Type} {g : Prop} (h : g) (f : Unit → Demonic α) :
    (assert g >>= f) = f () := by
  rw [assert_of_pos h, pure_bind]

theorem assert_bind_of_neg {α : Type} {g : Prop} (h : ¬g) (f : Unit → Demonic α) :
    (assert g >>= f) = fail := by
  rw [assert_of_neg h, fail_bind]

theorem bind_congr {α β : Type} {x : Demonic α} {f₁ f₂ : α → Demonic β}
    (h : wp x (fun a => f₁ a = f₂ a) estack⟨⟩) : (x >>= f₁) = (x >>= f₂) :=
  Demonic.ext fun _ _ => by
    simp only [wp_bind_eq]
    exact propext ⟨fun h₁ => WP.wp_mono_post (x := x) (fun _ ⟨he, hq⟩ => he ▸ hq) (x.meet h h₁),
     fun h₂ => WP.wp_mono_post (x := x) (fun _ ⟨he, hq⟩ => he ▸ hq) (x.meet h h₂)⟩

end Demonic

instance {α : Type} : PartialOrder (Demonic α) :=
  inferInstanceAs (PartialOrder (FlatOrder (Demonic.fail : Demonic α)))
instance {α : Type} : CCPO (Demonic α) := inferInstanceAs (CCPO (FlatOrder (Demonic.fail : Demonic α)))

private theorem Demonic.eq_of_le {α : Type} {x y : Demonic α} (h : x ⊑ y) (hx : x ≠ Demonic.fail) :
    x = y := by
  cases h with
  | bot => exact absurd rfl hx
  | refl => rfl

private theorem Demonic.bind_of_fail {α β : Type} {x : Demonic α} {f : α → Demonic β}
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
