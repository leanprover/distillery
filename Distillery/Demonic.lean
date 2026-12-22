import Distillery.Refinement

/-!
# The `Demonic` effect

A program in `Demonic α` is a predicate transformer `PredTrans Prop EStack⟨⟩ α` that is
`PredTrans.IsConjunctive`: `wp x Q E` holds if every run of `x` ends in a value that satisfies `Q`,
`wp x` is monotone, and it preserves binary conjunctions of postconditions. Every such
transformer is `fail` (undefined behaviour, `wp = ⊥`) or the filter `{Q | wp x Q E}` on `α`
(`selectFilter`). The principal filter of `p` is `select p` (any value satisfying `p`,
`wp Q = ∀ a, p a → Q a`): a singleton `p` is determined behaviour, and a larger `p` unspecified
behaviour. A `bind` fails if its first program fails or if the continuation fails on a set of
values whose complement is outside the filter of the first program.

`assert g` continues if `g` holds and fails otherwise. `unknown` returns any value. An abstract
program carries the side conditions of the concrete program, such as mapped memory, as `assert`s,
and it states the values that the concrete program leaves unspecified with `unknown` or `select`.

Programs are equal if their `wp`s are (`Demonic.ext`). A Mathlib `Filter` gives a program through
`selectFilter`. The intersection of the sets of a filter can be empty, as for the filter of large
enough numbers, so proofs about runs use `wp` and `meet`, not outcome sets.
-/

open Std.WP Lean.Order Distillery

namespace Distillery

def Demonic (α : Type) : Type := { t : PredTrans Prop EStack⟨⟩ α // t.IsConjunctive }

namespace Demonic

instance {α : Type} : WP (Demonic α) α Prop EStack⟨⟩ where
  trans x := x.1

private theorem meet_fun_eq {α : Type} (Q Q' : α → Prop) : (Q ⊓ Q') = fun a => Q a ∧ Q' a :=
  funext fun a => by rw [meet_apply, meet_prop_eq_and]

theorem meet {α : Type} (x : Demonic α) {Q Q' : α → Prop} {E : EStack⟨⟩} (h₁ : wp x Q E)
    (h₂ : wp x Q' E) : wp x (fun a => Q a ∧ Q' a) E := by
  have h := x.2.meet_apply_le Q Q' E E (by rw [meet_prop_eq_and]; exact ⟨h₁, h₂⟩)
  rwa [meet_fun_eq] at h

private theorem conjunctive_of_meet {α : Type} {t : PredTrans Prop EStack⟨⟩ α}
    (h : ∀ {Q Q' : α → Prop}, t.apply Q () → t.apply Q' () → t.apply (fun a => Q a ∧ Q' a) ()) :
    t.IsConjunctive := by
  refine ⟨fun Q Q' _ _ hm => ?_⟩
  rw [meet_prop_eq_and] at hm
  rw [meet_fun_eq]
  exact h hm.1 hm.2

@[ext] theorem ext {α : Type} {x y : Demonic α} (h : ∀ Q E, wp x Q E = wp y Q E) : x = y :=
  Subtype.ext (PredTrans.ext h)

/-- Any value in a set of the filter `F`. -/
def selectFilter {α : Type} (F : (α → Prop) → Prop)
    (mono : ∀ {Q Q' : α → Prop}, (∀ a, Q a → Q' a) → F Q → F Q')
    (meet : ∀ {Q Q' : α → Prop}, F Q → F Q' → F fun a => Q a ∧ Q' a) : Demonic α :=
  ⟨PredTrans.mk (fun Q _ => F Q) fun hQ _ => mono hQ, conjunctive_of_meet meet⟩

/-- Undefined behaviour. -/
def fail {α : Type} : Demonic α := selectFilter (fun _ => False) (fun _ h => h) (fun h _ => h)

/-- Any value that satisfies `p`. -/
def select {α : Type} (p : α → Prop) : Demonic α :=
  selectFilter (fun Q => ∀ a, p a → Q a) (fun h hx a hp => h a (hx a hp))
    (fun h₁ h₂ a hp => ⟨h₁ a hp, h₂ a hp⟩)

/-- Any value. -/
def unknown {α : Type} : Demonic α := select fun _ => True

/-- Continues if `g` holds. Fails otherwise. -/
def assert (g : Prop) : Demonic Unit :=
  selectFilter (fun Q => g ∧ Q ()) (fun h hq => ⟨hq.1, h _ hq.2⟩)
    (fun h₁ h₂ => ⟨h₁.1, h₁.2, h₂.2⟩)

instance : Monad Demonic where
  pure a := ⟨Pure.pure a, conjunctive_of_meet fun h₁ h₂ => ⟨h₁, h₂⟩⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, conjunctive_of_meet fun h₁ h₂ =>
    WP.wp_mono_post (x := x) (fun a h => (f a).meet h.1 h.2) (x.meet h₁ h₂)⟩

instance : LawfulMonad Demonic := LawfulMonad.mk'
  (id_map := fun _ => rfl) (pure_bind := fun _ _ => rfl) (bind_assoc := fun _ _ _ => rfl)

instance : MonadicWP Demonic Prop EStack⟨⟩ where
  toWP _ := inferInstance

instance : MonadicWP.IsDistrib Demonic where
  trans_pure _ := rfl
  trans_bind _ _ := rfl

@[simp] theorem wp_pure_eq {α : Type} (a : α) (Q : α → Prop) (E : EStack⟨⟩) :
    wp (pure a : Demonic α) Q E = Q a := rfl

theorem wp_bind_eq {α β : Type} (x : Demonic α) (f : α → Demonic β) (post : β → Prop) (epost : EStack⟨⟩) :
    wp (x >>= f) post epost = wp x (fun a => wp (f a) post epost) epost := rfl

@[simp] theorem wp_map_eq {α β : Type} (f : α → β) (x : Demonic α) (Q : β → Prop) (E : EStack⟨⟩) :
    wp (f <$> x) Q E = wp x (fun a => Q (f a)) E := by
  rw [map_eq_pure_bind, wp_bind_eq]
  simp only [wp_pure_eq]

@[simp] theorem wp_fail_eq {α : Type} (Q : α → Prop) (E : EStack⟨⟩) :
    wp (fail : Demonic α) Q E = ⊥ := by
  rw [bot_prop_eq]
  rfl

@[simp] theorem wp_unknown_eq {α : Type} (Q : α → Prop) (E : EStack⟨⟩) :
    wp (unknown : Demonic α) Q E = ∀ a, Q a :=
  propext ⟨fun h a => h a trivial, fun h a _ => h a⟩

@[simp] theorem wp_assert_eq (g : Prop) (Q : Unit → Prop) (E : EStack⟨⟩) :
    wp (assert g) Q E = (g ∧ Q ()) := rfl

theorem assert_of_pos {g : Prop} (h : g) : assert g = pure () :=
  Demonic.ext fun _ _ => propext ⟨And.right, fun hq => ⟨h, hq⟩⟩

theorem assert_of_neg {g : Prop} (h : ¬g) : assert g = fail :=
  Demonic.ext fun _ _ => propext ⟨fun hq => h hq.1, False.elim⟩

theorem assert_bind_of_pos {α : Type} {g : Prop} (h : g) (f : Unit → Demonic α) :
    (assert g >>= f) = f () := by
  rw [assert_of_pos h, pure_bind]

theorem assert_bind_of_neg {α : Type} {g : Prop} (h : ¬g) (f : Unit → Demonic α) :
    (assert g >>= f) = fail := by
  rw [assert_of_neg h]
  rfl

end Demonic

end Distillery

namespace Distillery

/-! With `Distillery` open, monad lifts print as the lifted computation, the way the `do` elaborator
inserts them. -/

@[scoped app_unexpander liftM] def unexpandLiftM : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

@[scoped app_unexpander MonadLiftT.monadLift] def unexpandMonadLift : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

end Distillery
