import Distillery

/-!
# The facts of a `wrp` goal in its `wp` goals

The split of the program `branch o` gives the hypothesis `o = some v`. The spec of `check o` leaves a `wp`
goal, in which core's `solve` reduces the `match` on `o` with this hypothesis, as `vcgen` does. So no
condition with the hypotheses `o = some v` and `o = none` remains.

The test pins `Scope.toCore` and `Scope.ofCore` of the deviation "one worklist for `wrp` and `wp` goals" (`D1`) of
`dev/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery Distillery.Concretization

namespace WpGoalFacts

abbrev M := StateT Nat Demonic

@[local distill_pure] theorem abs_refl {α : Type} {c : α} : PureRefinement c c True Eq := fun _ => rfl

def check (o : Option Nat) : M Unit := match o with | some _ => pure () | none => Demonic.fail

@[local distill high] theorem RefSpec.check {β AV : Type} (o : Option Nat) (k : Unit → M β)
    (a : StateT Nat Demonic AV) (Q : β → AV → Nat → Prop) (E : EStack⟨⟩) :
    ⦃fun s => wp (check o) (fun u s' => id s' = id s ∧ wrp (ofStateRepr id) (k u) a Q E s') E s⦄
      (check o >>= k) ⪯[ofStateRepr id] a ⦃Q; E⦄ :=
  Refinement.stutter (R := fun u => wrp (ofStateRepr id) (k u) a Q E)
    (fun X => ⟨fun s hs => by
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred] at hs
      refine WP.wp_mono (x := WpGoalFacts.check o) (fun u s' h => ?_) PartialOrder.rel_refl s hs.1
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨h.2, h.1 ▸ hs.2⟩⟩)
    fun _ => ⟨PartialOrder.rel_refl⟩

def branch (o : Option Nat) : M Nat := match o with | some _ => check o >>= fun _ => pure 1 | none => pure 0

example (o : Option Nat) :
    ⦃(⊤ : Nat → Prop)⦄ (branch o) ⪯[ofStateRepr id]
      (match o with | some _ => pure 1 | none => pure 0 : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill [branch, check]

/-! The precondition states `t = x`. Core's `solve` uses a hypothesis `x = t` only, so it splits the `match` of
the `wp` goal. -/

example (o : Option Nat) :
    ⦃(⌜some 3 = o⌝ : Nat → Prop)⦄ (check o >>= fun _ => pure 1) ⪯[ofStateRepr id]
      (pure 1 : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill [check] with finish

/-! The precondition `v = 7` of the `wp` goal gives core's `solve` a rewrite rule for `v`. The value `v + 1` of the
continuation keeps the variable `v`, which the entry `PureRefinement v x True Eq` abstracts. -/

@[local distill_pure high] theorem abs_succ {c a : Nat} {P : Prop} (h : PureRefinement c a P Eq) :
    PureRefinement (c + 1) (a + 1) P Eq := fun hp => by rw [h hp]

abbrev γ : Concretization (Nat → Prop) (Nat → Prop) := Concretization.id

def touch (_v : Nat) : M Unit := pure ()

def readTouch (k : Nat → M Nat) : M Nat := do let v ← get; touch v; k v

@[local distill high] theorem RefSpec.readTouch (k f : Nat → M Nat) (Q : Nat → Nat → Nat → Prop)
    (E : EStack⟨⟩)
    (h : ∀ v s, (v = 7) ⊑ wp (touch v) (fun _ s' => s' = s ∧
      ∀ x, PureRefinement v x True Eq → wrp γ (k v) (f x) Q E s') E s) :
    ⦃fun s => s = 7⦄ (WpGoalFacts.readTouch k) ⪯[γ] (do let x ← get; f x) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, Concretization.id_pred] at hs
  obtain ⟨hs, ha⟩ := hs
  have h1 := (h s s hs).2 s (PureRefinement.of_rel rfl)
  exact wrp_transport (P := fun s' => s' = s) (c := k s) (a := f s) (Q := Q) (E := E)
    (fun s' hs' => hs' ▸ h1) Qa Ea s (by
      simp only [meet_apply, meet_prop_eq_and, Concretization.id_pred]; exact ⟨True.intro, ha⟩)

distill_def touchA : M Nat from
  ⦃fun s => s = 7⦄ (readTouch fun v => pure (v + 1)) ⪯[γ] touchA ⦃fun a b _ => a = b⦄
  using [touch] with finish

/--
info: def WpGoalFacts.touchA : M Nat :=
do
  let x ← get
  pure (x + 1)
-/
#guard_msgs in
#print touchA

/-! The attribute `@[distill]` on a definition unfolds it, and on an equation it rewrites the program, as
`@[spec]` does. -/

attribute [local distill] branch

def branchTwin (o : Option Nat) : M Nat := branch o

@[local distill] theorem branchTwin_eq (o : Option Nat) : branchTwin o = branch o := rfl

example (o : Option Nat) :
    ⦃(⊤ : Nat → Prop)⦄ (branchTwin o) ⪯[ofStateRepr id]
      (match o with | some _ => pure 1 | none => pure 0 : StateT Nat Demonic Nat) ⦃fun cv av => ⌜cv = av⌝⦄ := by
  distill [check]

end WpGoalFacts
