import Distillery.FixLoop
import Distillery.Refinement
import Distillery.Spec.Loop
import Distillery.Demonic.StateT
import Distillery.Tactic.Distill.Command

/-!
# Lockstep loops over `ExceptT ε (StateT σ Demonic)`

`RefSpec.ofStateRepr.forIn_fixLoop_ExceptT` refines a `FixLoop` loop to a `FixLoop` loop of the abstract program under a
state representation `view`: the relation `R c t a` between the concrete loop value `c`, the
concrete state `t` and the abstract loop value `a` holds at the start, and one iteration of the two
bodies keeps it, both continue or both stop. The post of a body matches on the concrete step only
and names the abstract step through `∃`: a concrete `.yield c` is related to an abstract
`.yield a` with `R c t a`, a concrete `.done c` to an abstract `.done a` with `Q c a t`. The relation comes before the equation of the steps, so `a` is solved before the abstract step is assigned. An applied
post reduces on the concrete constructor, and the abstract step is a witness, which `distill`
synthesizes. `stepRel_iff` states the post as a `match` on both steps, the form of
`RefSpec.forIn_fixLoop_lockstep`, which proves the spec.

Abstract values come from witnesses and value rules: the loop leaves `pure (.yield c)` and
`pure (.done c)` refine `pure ra` for any abstract step `ra` (`RefSpec.ofStateRepr.pure_forInStep_ExceptT`).
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)

namespace Distillery

theorem admissible_wp_imp {ε σ α : Type} (Q : α → σ → Prop) (E : (ε → σ → Prop) × EStack⟨⟩)
    (s : σ) (R : Prop) : admissible fun u : ExceptT ε (StateT σ Demonic) α => wp u Q E s → R := by
  intro ch hch hall hw
  obtain ⟨u, hu, hwu⟩ := WPCont.wp_csup_le (Prog := ExceptT ε (StateT σ Demonic) α) hch Q E
    (R := fun s => ∃ u, ch u ∧ wp u Q E s) (fun u hu s hwu => ⟨u, hu, hwu⟩) s hw
  exact hall u hu hwu

@[spec_invariant_type, simp, grind =]
def LockstepInvariant (βc σ βa : Type) := βc → σ → βa → Prop

theorem stepRel_iff {βc βa σ : Type} (R : βc → σ → βa → Prop) (Q : βc → βa → σ → Prop)
    (rc : ForInStep βc) (ra : ForInStep βa) (t : σ) :
    (match rc with
      | .yield c => ∃ a, R c t a ∧ ra = .yield a
      | .done c => ∃ a, Q c a t ∧ ra = .done a) ↔
    (match rc, ra with
      | .yield c, .yield a => R c t a
      | .done c, .done a => Q c a t
      | _, _ => False) := by
  cases rc <;> cases ra <;> simp

section
variable {εc εa σc σa : Type} {view : σc → σa} {E : (εc → εa → σc → Prop) × EStack⟨⟩}

theorem RefSpec.ofStateRepr.forIn_fixLoop_ExceptT {βc βa : Type} (R : LockstepInvariant βc σc βa) (cinit : βc) (ainit : βa)
    {fc : Unit → βc → ExceptT εc (StateT σc Demonic) (ForInStep βc)}
    {fa : βa → ExceptT εa (StateT σa Demonic) (ForInStep βa)}
    {Q : βc → βa → σc → Prop}
    (hbody : ∀ c a, (fun t => R c t a) ⊑
      wrp (ofStateRepr view) (fc () c) (fa a) (fun rc ra t => match rc with
        | .yield c' => ∃ a', R c' t a' ∧ ra = .yield a'
        | .done c' => ∃ a', Q c' a' t ∧ ra = .done a') E) :
    (fun t => R cinit t ainit) ⊑ wrp (ofStateRepr view) (FixLoop.mk.forIn cinit fc)
      (FixLoop.mk.forIn ainit fun _ a => fa a) Q E := by
  haveI : Nonempty βa := ⟨ainit⟩
  refine RefSpec.forIn_fixLoop_lockstep (fa := fun _ a => fa a)
    (fun _ X => Concretization.ofStateRepr_pred_iSup view X) (fun c a t => R c t a)
    fun c a => PartialOrder.rel_trans (hbody c a) (wrp_mono_post fun rc ra t h => ?_)
  have h := (stepRel_iff R Q rc ra t).mp h
  cases rc <;> cases ra <;> first | exact h | exact h.elim

theorem RefSpec.ofStateRepr.forIn_fixLoop_bind_ExceptT {βc βa γc γa : Type} (R D : LockstepInvariant βc σc βa) (cinit : βc)
    (ainit : βa) {fc : Unit → βc → ExceptT εc (StateT σc Demonic) (ForInStep βc)}
    {fa : βa → ExceptT εa (StateT σa Demonic) (ForInStep βa)} {kc : βc → ExceptT εc (StateT σc Demonic) γc}
    {ka : βa → ExceptT εa (StateT σa Demonic) γa} {Q : γc → γa → σc → Prop}
    (hbody : ∀ c a, (fun t => R c t a) ⊑
      wrp (ofStateRepr view) (fc () c) (fa a) (fun rc ra t => match rc with
        | .yield c' => ∃ a', R c' t a' ∧ ra = .yield a'
        | .done c' => ∃ a', D c' t a' ∧ ra = .done a') E)
    (hk : ∀ c a, (fun t => D c t a) ⊑ wrp (ofStateRepr view) (kc c) (ka a) Q E) :
    (fun t => R cinit t ainit) ⊑ wrp (ofStateRepr view) (FixLoop.mk.forIn cinit fc >>= kc)
      ((FixLoop.mk.forIn ainit fun _ a => fa a) >>= ka) Q E := by
  have h := RefSpec.ofStateRepr.forIn_fixLoop_ExceptT (view := view) (Q := fun c a t => D c t a) R cinit ainit hbody
  exact PartialOrder.rel_trans (PartialOrder.rel_trans h (wrp_mono_post (fun c a => hk c a))) RefSpec.bind

theorem RefSpec.ofStateRepr.forIn_fixLoop_pure_ExceptT {βc βa γa : Type} (R D : LockstepInvariant βc σc βa) (cinit : βc)
    (ainit : βa) {fc : Unit → βc → ExceptT εc (StateT σc Demonic) (ForInStep βc)}
    {fa : βa → ExceptT εa (StateT σa Demonic) (ForInStep βa)} {ka : βa → ExceptT εa (StateT σa Demonic) γa}
    {Q : βc → γa → σc → Prop}
    (hbody : ∀ c a, (fun t => R c t a) ⊑
      wrp (ofStateRepr view) (fc () c) (fa a) (fun rc ra t => match rc with
        | .yield c' => ∃ a', R c' t a' ∧ ra = .yield a'
        | .done c' => ∃ a', D c' t a' ∧ ra = .done a') E)
    (hk : ∀ c a, (fun t => D c t a) ⊑
      wrp (ofStateRepr view) (Pure.pure c : ExceptT εc (StateT σc Demonic) βc) (ka a) Q E) :
    (fun t => R cinit t ainit) ⊑ wrp (ofStateRepr view) (FixLoop.mk.forIn cinit fc)
      ((FixLoop.mk.forIn ainit fun _ a => fa a) >>= ka) Q E := by
  simpa only [bind_pure] using RefSpec.ofStateRepr.forIn_fixLoop_bind_ExceptT (kc := Pure.pure) R D cinit ainit hbody hk

variable {βc βa : Type} {Q : ForInStep βc → ForInStep βa → σc → Prop}

@[distill] theorem RefSpec.ofStateRepr.pure_forInStep_ExceptT (c : ForInStep βc) (a : ForInStep βa) :
    (fun t => Q c a t) ⊑ wrp (ofStateRepr view)
      (Pure.pure c : ExceptT εc (StateT σc Demonic) (ForInStep βc))
      (Pure.pure a : ExceptT εa (StateT σa Demonic) (ForInStep βa)) Q E :=
  wrp_pure (Q := Q) c a

end

end Distillery
