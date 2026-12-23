module

public import Std.WP

/-!
# The `Demonic` effect

`Demonic α` is the effect of abstract programs. It states a specification in the way of a
programming language standard, which leaves some behaviour undefined and some values unspecified.
A program `x : Demonic α` is its weakest precondition, a predicate transformer
`PredTrans Prop EStack⟨⟩ α` that preserves conjunctions of postconditions: `wp x Q E` holds if
every run of `x` ends in a value that satisfies `Q`. The choice between the runs is demonic: `x`
satisfies `Q` only if every run does.

`select p` returns any value that satisfies `p`, and `wp (select p) Q E = ∀ a, p a → Q a`. For
example, `wp (select (· < 4) : Demonic Nat) (· < 10) E` holds. `fail` is undefined behaviour, with
`wp fail Q E = ⊥`, and `magic` has no run, with `wp magic Q E = True`. `assert g` continues if `g`
holds and fails otherwise, `assume g` continues if `g` holds and is `magic` otherwise, and `unknown`
returns any value. An abstract program states the side conditions of a concrete program, such as
mapped memory, with `assert`, and the values that the concrete program leaves unspecified with
`select`.

Every program is `fail` or a `select` from a filter of postconditions (`selectFilter`). Programs
are equal if their `wp`s are equal (`Demonic.ext`).
-/

public section

open Std.WP Lean.Order

namespace Distillery

@[expose] def Demonic (α : Type) : Type := { t : PredTrans Prop EStack⟨⟩ α // t.IsConjunctive }

namespace Demonic

private theorem meet_fun_eq {α : Type} (Q Q' : α → Prop) : (Q ⊓ Q') = fun a => Q a ∧ Q' a :=
  funext fun a => by rw [meet_apply, meet_prop_eq_and]

theorem conjunctive_of_meet {α : Type} {t : PredTrans Prop EStack⟨⟩ α}
    (h : ∀ {Q Q' : α → Prop}, t.apply Q () → t.apply Q' () → t.apply (fun a => Q a ∧ Q' a) ()) :
    t.IsConjunctive := by
  refine ⟨fun Q Q' _ _ hm => ?_⟩
  rw [meet_prop_eq_and] at hm
  rw [meet_fun_eq]
  exact h hm.1 hm.2

/-- Any value in a set of the filter `F`. -/
def selectFilter {α : Type} (F : (α → Prop) → Prop)
    (mono : ∀ {Q Q' : α → Prop}, (∀ a, Q a → Q' a) → F Q → F Q')
    (meet : ∀ {Q Q' : α → Prop}, F Q → F Q' → F fun a => Q a ∧ Q' a) : Demonic α :=
  ⟨PredTrans.mk (fun Q _ => F Q) fun hQ _ => mono hQ, conjunctive_of_meet fun h₁ h₂ => by
    rw [PredTrans.apply_mk] at *
    exact meet h₁ h₂⟩

/-- Undefined behaviour. -/
def fail {α : Type} : Demonic α := selectFilter (fun _ => False) (fun _ h => h) (fun h _ => h)

/-- Any value that satisfies `p`. -/
def select {α : Type} (p : α → Prop) : Demonic α :=
  selectFilter (fun Q => ∀ a, p a → Q a) (fun h hx a hp => h a (hx a hp))
    (fun h₁ h₂ a hp => ⟨h₁ a hp, h₂ a hp⟩)

/-- No run. -/
def magic {α : Type} : Demonic α := select fun _ => False

/-- Any value. -/
def unknown {α : Type} : Demonic α := select fun _ => True

/-- Continues if `g` holds. Fails otherwise. -/
def assert (g : Prop) : Demonic Unit :=
  selectFilter (fun Q => g ∧ Q ()) (fun h hq => ⟨hq.1, h _ hq.2⟩)
    (fun h₁ h₂ => ⟨h₁.1, h₁.2, h₂.2⟩)

/-- Continues if `g` holds. Has no run otherwise. -/
def assume (g : Prop) : Demonic Unit := select fun _ => g

instance : Monad Demonic where
  pure a := ⟨Pure.pure a, inferInstanceAs (PredTrans.pure a).IsConjunctive⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1,
    haveI := x.2; haveI := fun a => (f a).2; inferInstance⟩

end Demonic

end Distillery
