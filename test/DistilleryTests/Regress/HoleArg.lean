import DistilleryTests.Regress.Split

/-!
# A hole applied to a compound abstract value

In `progPure`, the bind receives the value of `pure (x + 1)`, so the goal of the continuation has
the abstract program `?k (x + 1)`: a hole applied to a compound term, which no hole fill covers. The
value solver recorded the solution `PureRefinement (x + 1) (x + 1) True Eq`, so the run proves the
goal for a variable `y` with the entry `PureRefinement (x + 1) y True Eq`, and the hole is `?k y`.
The continuation abstracts `set (x + 1)` to `set y`.

In `catchN 2 x`, the inner handler throws `x + 1`, and the goal of the outer handler has the
abstract program `?h (x + 1)` in the same way. The test pins the deviation "synthesis holes" of
`docs/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery SplitTest

namespace HoleArgTest

attribute [local distill] wrp_bind

@[local distill_pure] theorem abs_add {a b x y : Nat} {P₁ P₂ : Prop} (h₁ : PureRefinement a x P₁ Eq)
    (h₂ : PureRefinement b y P₂ Eq) : PureRefinement (a + b) (x + y) (P₁ ∧ P₂) Eq :=
  fun ⟨p₁, p₂⟩ => by rw [h₁ p₁, h₂ p₂]

@[local distill] theorem wrp_pure_SM {α : Type} (c a : α) {Q : α → α → Nat → Prop} {E : EStack⟨⟩} :
    (fun s => PureRefinement c a True Eq ∧ Q c a s)
      ⊑ wrp (γ Nat) (pure c : SM Nat α) (pure a : SM Nat α) Q E :=
  fun s h => wrp_pure (Q := Q) (E := E) c a s h.2

def progPure (x : Nat) : SM Nat Unit := do
  let y ← (pure (x + 1) : SM Nat Nat)
  set y

synth_def progPureA (x : Nat) : SM Nat Unit from
  ⦃fun _ => True⦄ (progPure x) ⪯[γ Nat] progPureA ⦃fun _ _ _ => True⦄
  by distill [progPure]

/--
info: def HoleArgTest.progPureA : Nat → SM Nat Unit :=
fun x => do
  let y ← pure (x + 1)
  set y
-/
#guard_msgs in
#print progPureA

abbrev γe : Concretization Prop Prop := Concretization.id Prop

@[local distill] theorem wrp_throw_Nat (ec ea : Nat) {Q : Nat → Nat → Prop} {E : Nat → Nat → Prop} :
    (PureRefinement ec ea True Eq ∧ E ec ea) ⊑
      wrp γe (MonadExceptOf.throw ec : Except Nat Nat) (MonadExceptOf.throw ea : Except Nat Nat) Q E :=
  fun h => wrp_throw_Except ec ea h.2

attribute [local distill] wrp_tryCatch_Except

def catchN : Nat → Nat → Except Nat Nat
  | 0, x => MonadExceptOf.throw x
  | n+1, x => MonadExceptOf.tryCatch (catchN n x) fun e => MonadExceptOf.throw (e + 1)

synth_def catchA (x : Nat) : Except Nat Nat from
  ⦃True⦄ (catchN 2 x) ⪯[γe] catchA ⦃fun _ _ => True; (fun e e' => e = e')⦄
  by distill [catchN] with finish

/--
info: def HoleArgTest.catchA : Nat → Except Nat Nat :=
fun x =>
  MonadExceptOf.tryCatch (MonadExceptOf.tryCatch (MonadExceptOf.throw x) fun x => MonadExceptOf.throw (x + 1)) fun y =>
    MonadExceptOf.throw (y + 1)
-/
#guard_msgs in
#print catchA

end HoleArgTest
