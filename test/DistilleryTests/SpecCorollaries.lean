import Distillery

/-!
# The specialized specs are instances of the specs of `Distillery.Spec`

Each `example` states a spec of the library with its specialized type and proves it from a spec of
`Distillery/Spec/`. The specs of `Distillery.Spec` hold for every concretization or every base
monad. This file pins that the specialized statements follow from them by instantiation and by the
consequence lemmas.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr ofStateRepr_pred ofStateRel)

variable {Cσ Aσ CV CV₂ AV : Type}

example (f : Cσ → Aσ) (c₁ : StateT Cσ Demonic CV) (c₂ : CV → StateT Cσ Demonic CV₂)
    (a : StateT Aσ Demonic AV) (Q : CV₂ → AV → Cσ → Prop) (E : EStack⟨⟩) :
    (fun s => wp c₁ (fun v s' => f s' = f s ∧ wrp (ofStateRepr f) (c₂ v) a Q E s') E s)
      ⊑ wrp (ofStateRepr f) (c₁ >>= c₂) a Q E :=
  Spec.ofStateRepr.bind_stutter_StateT f fun _ => PartialOrder.rel_refl

example (f : Cσ → Aσ) (c : StateT Cσ Demonic CV) (av : AV) (Q : CV → AV → Cσ → Prop)
    (E : EStack⟨⟩) :
    (fun s => wp c (fun v s' => f s' = f s ∧ Q v av s') E s)
      ⊑ wrp (ofStateRepr f) c (pure av : StateT Aσ Demonic AV) Q E :=
  Spec.ofStateRepr.pure_StateT f av fun _ => PartialOrder.rel_refl

example (J : Cσ → Aσ → Prop) (c : StateT Cσ Demonic CV) (av : AV)
    (Q : CV → AV → Cσ → Prop) (E : EStack⟨⟩) :
    (⨅ as, (J · as) ⇨ wp c (fun v s' => J s' as ∧ Q v av s') E)
      ⊑ wrp (ofStateRel J) c (pure av : StateT Aσ Demonic AV) Q E :=
  Spec.ofStateRel.pure_StateT J av fun _ => PartialOrder.rel_refl

example (J : Cσ → Aσ → Prop) :
    ⦃(⊤ : Cσ → Prop)⦄ (get : StateT Cσ Demonic Cσ) ⪯[ofStateRel J]
      (get : StateT Aσ Demonic Aσ) ⦃fun cs as s => s = cs ∧ J cs as⦄ :=
  ⟨Spec.ofStateRel.get_StateT J⟩

example (P : Cσ → Prop) (a : StateT Cσ Demonic CV) :
    ⦃P⦄ a ⪯[ofStateRel (Eq : Cσ → Cσ → Prop)] a ⦃fun cv av => ⌜cv = av⌝⦄ :=
  ⟨Spec.ofStateRel.refl P a _⟩

example {βc βa : Type} {J : Cσ → Aσ → Prop}
    (R : βc → βa → Cσ → Prop) {Q : βc → βa → Cσ → Prop} {cinit : βc} {ainit : βa}
    {fc : Unit → βc → StateT Cσ Demonic (ForInStep βc)}
    {fa : Unit → βa → StateT Aσ Demonic (ForInStep βa)}
    (hbody : ∀ bc ba, ⦃R bc ba⦄ (fc () bc) ⪯[ofStateRel J] (fa () ba)
      ⦃fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[ofStateRel J]
      (forIn FixLoop.mk ainit fa) ⦃Q⦄ :=
  haveI : Nonempty βa := ⟨ainit⟩
  ⟨Spec.forIn_fixLoop_lockstep (fun _ X => Concretization.ofStateRel_pred_iSup J X) R
    fun bc ba => (hbody bc ba).le_wrp⟩

example {εc εa σc σa βc βa : Type} {view : σc → σa} {E : (εc → εa → σc → Prop) × EStack⟨⟩}
    (R : LockstepInvariant βc σc βa) (cinit : βc) (ainit : βa)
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
  refine Spec.forIn_fixLoop_lockstep (fa := fun _ a => fa a)
    (fun _ X => Concretization.ofStateRepr_pred_iSup view X) (fun c a t => R c t a)
    fun c a => PartialOrder.rel_trans (hbody c a) (wrp_mono_post fun rc ra t h => ?_)
  cases rc <;> cases ra <;> first | (simp at h; done) | simpa using h

example {CProg AProg CVal AVal : Type} [WP CProg CVal Prop EStack⟨⟩] [WP AProg AVal Prop EStack⟨⟩]
    {γ : Concretization Prop Prop} {c : CProg} {a : AProg} {P P' : Prop} {Q : CVal → AVal → Prop}
    {E : EStack⟨⟩} (h : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄) (hP : P' ⊑ P) : ⦃P'⦄ c ⪯[γ] a ⦃Q; E⦄ :=
  ⟨h.entails_wrp_of_pre hP⟩
