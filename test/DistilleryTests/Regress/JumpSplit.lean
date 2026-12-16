import DistilleryTests.Regress.Split

/-!
# A split whose branches jump to an abstract join point

In `prog`, the postcondition of `step v` contains the continuation `set v`. In `step`, the `then`
branch of the dependent `if` throws, and the do-elaborator shares the code
after the `if` through a join point `__do_jp`. The `else` branch is the jump `__do_jp ()`. The run
gives the abstract program a join point, and the jump closes its goal with the spec of the join
point, which states the postcondition of the `if`. So the split of the `if` keeps its
postcondition, which contains the continuation, and the run does not weaken it to a hypothesis.

The test pins the deviation "synthesis holes in their context" of `docs/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery SplitTest

namespace JumpSplitTest

abbrev EM := ExceptT String (StateT Nat Demonic)

theorem wp_get_EM (Q : Nat → Nat → Prop) (E : (String → Nat → Prop) × EStack⟨⟩) (s : Nat) :
    wp (get : EM Nat) Q E s = Q s s := rfl

theorem wp_set_EM (v : Nat) (Q : PUnit → Nat → Prop) (E : (String → Nat → Prop) × EStack⟨⟩)
    (s : Nat) : wp (set v : EM PUnit) Q E s = Q ⟨⟩ v := rfl

variable {E : (String → String → Nat → Prop) × EStack⟨⟩}

@[local distill] theorem wrp_get_EM {Q : Nat → Nat → Nat → Prop} :
    (fun s => ∀ x, PureRefinement s x True Eq → Q s x s) ⊑ wrp (γ Nat) (get : EM Nat) (get : EM Nat) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s h
  simp only [meet_apply, meet_prop_eq_and, Concretization.id_pred, wp_get_EM] at h ⊢
  rw [Concretization.post_pi]
  exact ⟨s, h.1 s (PureRefinement.of_rel rfl), h.2⟩

@[local distill] theorem wrp_set_EM (v w : Nat) {Q : PUnit → PUnit → Nat → Prop} :
    (fun _ => PureRefinement v w True Eq ∧ Q ⟨⟩ ⟨⟩ v)
      ⊑ wrp (γ Nat) (set v : EM PUnit) (set w : EM PUnit) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s h
  simp only [meet_apply, meet_prop_eq_and, Concretization.id_pred, wp_set_EM] at h ⊢
  obtain ⟨⟨hv, hq⟩, ha⟩ := h
  cases (hv trivial : v = w)
  rw [Concretization.post_pi]
  exact ⟨⟨⟩, hq, ha⟩

@[local distill high] theorem wrp_throw_bind_EM {α β : Type} (e : String) (k : α → EM β)
    {Q : β → β → Nat → Prop} :
    (fun s => E.1 e e s) ⊑ wrp (γ Nat) (throw e >>= k : EM β) (throw e : EM β) Q E :=
  PartialOrder.rel_trans (wrp_throw e e) (wrp_le_wrp_of_eq (γ := γ Nat) (a := (throw e : EM β))
    (rfl : (throw e >>= k : EM β) = throw e) Q E)

@[local distill] theorem wrp_pure_unit_EM {Q : Unit → Unit → Nat → Prop} :
    Q () () ⊑ wrp (γ Nat) (pure () : EM Unit) (pure () : EM Unit) Q E :=
  wrp_pure () ()

attribute [local distill] wrp_bind

@[local distill_pure] theorem abs_add {a b x y : Nat} {P₁ P₂ : Prop} (h₁ : PureRefinement a x P₁ Eq)
    (h₂ : PureRefinement b y P₂ Eq) : PureRefinement (a + b) (x + y) (P₁ ∧ P₂) Eq :=
  fun ⟨p₁, p₂⟩ => by rw [h₁ p₁, h₂ p₂]

@[local distill_pure] theorem abs_gt {a b x y : Nat} {P₁ P₂ : Prop} (h₁ : PureRefinement a x P₁ Eq)
    (h₂ : PureRefinement b y P₂ Eq) : PureRefinement (a > b) (x > y) (P₁ ∧ P₂) Eq :=
  fun ⟨p₁, p₂⟩ => by rw [h₁ p₁, h₂ p₂]

def step (v : Nat) : EM Unit := do
  let s ← get
  if _ : s > v then
    throw "s is too large"
  set (s + v)

def prog (v : Nat) : EM Unit := do
  step v
  set v

synth_def progA (v : Nat) : EM Unit from
  ⦃fun _ => True⦄ (prog v) ⪯[γ Nat] progA ⦃fun _ _ _ => True; (fun e e' _ => e = e', estack⟨⟩)⦄
  by distill [prog, step]

/--
info: def JumpSplitTest.progA : Nat → EM Unit :=
fun v => do
  do
    let x ← get
    have __do_jp : PUnit → ExceptT String (StateT Nat Demonic) PUnit := fun x_1 => set (x + v)
    if h : v < x then throw "s is too large" else __do_jp PUnit.unit
  set v
-/
#guard_msgs in
#print progA

end JumpSplitTest
