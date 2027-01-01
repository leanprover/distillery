module

public import Distillery.FixLoop.Basic
public import Distillery.RefSpec.Basic

/-!
# Refinement specs of loops

The specs relate two loops that run in lockstep: both bodies continue or both stop. An invariant relates
the concrete loop value `c` to the abstract loop value `a`. The user states it in the `invariants` section
of `distill`.

There are three families of specs:

* A `FixLoop` loop has the invariant `inv : LockstepInvariant βc βa CPred`. The assertion `inv false c a`
  holds before each iteration, and `inv true c a` holds after the loop. The specs hold under every
  concretization `γ` with `PreservesSup' γ.pred`.
* A loop over a collection `xs` with an instance `PureForIn`, such as a list, an array or a range, has the
  invariant `inv : Invariant α βc (βa → CPred)` of the `vcgen` specs. The assertion `inv pref suff c a`
  holds when the loop has run over the elements `pref` of `xs`, and the elements `suff` remain. The abstract
  loop runs over the abstract collection of `xs`.
* A loop `for h : x in xs` has the same invariant. Its collection has an instance `PureForIn'`. The specs
  `forIn'_pure*` mirror the specs `forIn_pure*`, and the abstract loop is a `forIn'` too.

Example. For `forIn FixLoop.mk 0 fun _ c => if c = n then pure (.done c) else pure (.yield (c + 1))` and
the invariant `fun _ c i _ => PureRefinement c i True Eq`, the abstract initial value is `0`, and the
condition `c = n` becomes `i = n`.

The post of a body matches on the concrete step, and `distill` synthesizes the abstract step `ra` from
the equation `ra = .yield a'` or `ra = .done a'`. A loop with the variables `i` and `s` runs with one loop
value `c`, a pair. Its body starts with
`have i := c.1; have s := c.2`, and the abstract body gets `have i := a.1; have s := a.2`.

Two questions determine the spec of a family. The first is whether the loop has a `return`. The `do`
elaborator then matches on the returned value after the loop with `Break.runK.match_1`, and the spec has
this match in its program. The second is whether the outermost exception layer of the concrete stack is an
exit layer, which has no counterpart in the abstract stack. A `throw` of the concrete body then becomes a
`return` of the abstract loop, and the exit relation of the goal gives the returned value.

|             | no exit layer                  | exit layer                          |
|-------------|--------------------------------|-------------------------------------|
| no `return` | `forIn_fixLoop`, `forIn_pure`  | `forIn_fixLoop_exit`, `forIn_pure_exit` |
| `return`    | `forIn_fixLoop_earlyReturn`, `forIn_pure_earlyReturn` | `forIn_fixLoop_exit_earlyReturn`, `forIn_pure_exit_earlyReturn` |

The specs for an exit layer without `return` apply to `forIn xs i f >>= k`. The `do` elaborator puts such a
`k` after every loop, and after a last loop, `k` is `fun _ => pure ()`. A rewrite with `bind_pure_unit`
removes this `k`. The variants `forIn_fixLoop_exit_tail`, `forIn_pure_exit_tail` and
`forIn'_pure_exit_tail` apply to the remaining `forIn xs i f`.

`Refinement.forIn_fixLoop` is the law of fixpoint induction behind the first family, and
`Refinement.forIn'_list` is the law of list induction behind the other two.
-/

public section

open Std.WP Lean.Order Std.Internal

namespace Distillery

universe u u₁ u₂ v w w' uρ uα

/-- The postcondition of a step of two loops in lockstep: both loops continue with values that `Y`
relates, or both stop with values that `D` relates. -/
@[expose] noncomputable def Refinement.stepPost {βc βa CPred : Type w} [CompleteLattice CPred]
    (Y D : βc → βa → CPred) : ForInStep βc → ForInStep βa → CPred
  | .yield c, .yield a => Y c a
  | .done c, .done a => D c a
  | _, _ => ⊥

open Refinement (stepPost)

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  {ERels₁ : Type u₁} [Monad CM] [Monad AM]
  [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM] [CompleteLattice ERels] [CompleteLattice ERels₁]
  {γ : Concretization CPred APred} {βc βa : Type w}
  [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
  [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels₁]
  {Q : βc → βa → CPred} {E : ERels} {E₁ : ERels₁}

private theorem forIn_step {P : CPred} {R : βc → βa → CPred} {fc : CM (ForInStep βc)}
    {fa : AM (ForInStep βa)} {gc : βc → CM βc} {ga : βa → AM βa}
    (hE : ∀ (k : ForInStep βa → APred) (Qa : βa → APred) (Ea : AEPosts), (∀ a, k (.done a) = Qa a) →
      EPostsConcretization.ePosts (CEPosts := CEPosts) γ E₁ k Ea ⊑
        EPostsConcretization.ePosts (CEPosts := CEPosts) γ E Qa Ea)
    (hbody : ⦃P⦄ fc ⪯[γ] fa ⦃stepPost R Q; E₁⦄)
    (hrec : ∀ c a, ⦃R c a⦄ (gc c) ⪯[γ] (ga a) ⦃Q; E⦄) :
    ⦃P⦄ (fc >>= fun r => match r with | .done c => Pure.pure c | .yield c => gc c) ⪯[γ]
      (fa >>= fun r => match r with | .done a => Pure.pure a | .yield a => ga a) ⦃Q; E⦄ := by
  refine ⟨PartialOrder.rel_trans hbody.le_wrp (PartialOrder.rel_trans
    (wrp_mono_post fun rc ra => ?_) (wrp_bind_of_le (E₁ := E₁) fun Qa Ea => ?_))⟩
  · cases rc <;> cases ra
    · exact wrp_pure (CM := CM) (AM := AM) (AV := βa) (E := E) _ _
    · exact bot_le _
    · exact bot_le _
    · exact (hrec _ _).le_wrp
  · exact hE _ Qa Ea fun a => MonadicWP.wp_pure_eq a Qa Ea

theorem Refinement.forIn_fixLoop [MonadTail CM] [MonadTail AM] [PreservesSup' γ.pred] [Nonempty βa]
    [WPCont (AM βa)] (R : βc → βa → CPred) {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hE : ∀ (k : ForInStep βa → APred) (Qa : βa → APred) (Ea : AEPosts), (∀ a, k (.done a) = Qa a) →
      EPostsConcretization.ePosts (CEPosts := CEPosts) γ E₁ k Ea ⊑
        EPostsConcretization.ePosts (CEPosts := CEPosts) γ E Qa Ea)
    (hbody : ∀ c a, ⦃R c a⦄ (fc () c) ⪯[γ] (fa () a) ⦃stepPost R Q; E₁⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] (forIn FixLoop.mk ainit fa) ⦃Q; E⦄ := by
  refine FixLoop.forIn_induct fa
    (fun g => ∀ c a, ⦃R c a⦄ (forIn FixLoop.mk c fc) ⪯[γ] (g a) ⦃Q; E⦄)
    (admissible_pi _ fun c => admissible_pi_apply _ fun a =>
      Refinement.admissible _ _ _ _)
    (fun g ih c a => ?_) cinit ainit
  rw [FixLoop.forIn_eq]
  exact forIn_step hE (hbody c a) ih

theorem Refinement.forIn'_list {α : Type u₂} {xs : List α} (R : List α → List α → βc → βa → CPred)
    {cinit : βc} {ainit : βa} {fc : (x : α) → x ∈ xs → βc → CM (ForInStep βc)}
    {fa : (x : α) → x ∈ xs → βa → AM (ForInStep βa)}
    (hE : ∀ (k : ForInStep βa → APred) (Qa : βa → APred) (Ea : AEPosts), (∀ a, k (.done a) = Qa a) →
      EPostsConcretization.ePosts (CEPosts := CEPosts) γ E₁ k Ea ⊑
        EPostsConcretization.ePosts (CEPosts := CEPosts) γ E Qa Ea)
    (hbody : ∀ pref cur suff (_h : xs = pref ++ cur :: suff) (hcur : cur ∈ xs) c a,
      ⦃R pref (cur :: suff) c a⦄ (fc cur hcur c) ⪯[γ] (fa cur hcur a)
        ⦃stepPost (R (pref ++ [cur]) suff) Q; E₁⦄)
    (hdone : ∀ c a, R xs [] c a ⊑ Q c a) :
    ⦃R [] xs cinit ainit⦄ (forIn' xs cinit fc) ⪯[γ] (forIn' xs ainit fa) ⦃Q; E⦄ := by
  suffices h : ∀ suff pref (h : xs = pref ++ suff) c a,
      ⦃R pref suff c a⦄ (forIn' suff c fun x hx => fc x (h ▸ List.mem_append_right pref hx)) ⪯[γ]
        (forIn' suff a fun x hx => fa x (h ▸ List.mem_append_right pref hx)) ⦃Q; E⦄ from
    h xs [] rfl cinit ainit
  intro suff
  induction suff with
  | nil =>
    intro pref h c a
    simp only [List.append_nil] at h
    subst h
    exact Refinement.pure_pure (hdone c a)
  | cons cur suff ih =>
    intro pref h c a
    rw [List.forIn'_cons, List.forIn'_cons]
    exact forIn_step hE (hbody pref cur suff h _ c a) (ih (pref ++ [cur]) (by simp [h]))

theorem Refinement.forIn_list {α : Type u₂} {xs : List α} (R : List α → List α → βc → βa → CPred)
    {cinit : βc} {ainit : βa} {fc : α → βc → CM (ForInStep βc)} {fa : α → βa → AM (ForInStep βa)}
    (hE : ∀ (k : ForInStep βa → APred) (Qa : βa → APred) (Ea : AEPosts), (∀ a, k (.done a) = Qa a) →
      EPostsConcretization.ePosts (CEPosts := CEPosts) γ E₁ k Ea ⊑
        EPostsConcretization.ePosts (CEPosts := CEPosts) γ E Qa Ea)
    (hbody : ∀ pref cur suff (_h : xs = pref ++ cur :: suff) c a,
      ⦃R pref (cur :: suff) c a⦄ (fc cur c) ⪯[γ] (fa cur a) ⦃stepPost (R (pref ++ [cur]) suff) Q; E₁⦄)
    (hdone : ∀ c a, R xs [] c a ⊑ Q c a) :
    ⦃R [] xs cinit ainit⦄ (forIn xs cinit fc) ⪯[γ] (forIn xs ainit fa) ⦃Q; E⦄ := by
  rw [← forIn'_eq_forIn xs cinit (fun x _ => fc x) fc fun _ _ _ => rfl,
    ← forIn'_eq_forIn xs ainit (fun x _ => fa x) fa fun _ _ _ => rfl]
  exact Refinement.forIn'_list R hE (fun pref cur suff h _ => hbody pref cur suff h) hdone

end

section
variable {CProg AProg : Type _} {CVal AVal : Type _} {CPred APred : Type w} {CEPosts AEPosts : Type w'}
  {ERels : Type u} [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts] [WP CProg CVal CPred CEPosts] [WP AProg AVal APred AEPosts]
  [CompleteLattice ERels] [EPostsConcretization CPred APred AVal CEPosts AEPosts ERels]

private theorem of_element {γ : Concretization CPred APred} {α : Type uα} {x : α} {P : CPred}
    {c : CProg} {a : AProg} {Q : CVal → AVal → CPred} {E : ERels}
    (h : ⦃⌜PureRefinement x x True Eq⌝ ⊓ P⦄ c ⪯[γ] a ⦃Q; E⦄) : ⦃P⦄ c ⪯[γ] a ⦃Q; E⦄ :=
  h.weaken_pre (le_meet _ _ _ (CompleteLattice.le_ofProp _ _ .refl) PartialOrder.rel_refl)

end

/-! ## One step of a loop with a `return`

The lemmas turn the postcondition of a body in a spec, which matches on the concrete step only, into the
postcondition of the laws, which matches on both steps. -/

/-- Runs the code `ka` after an abstract loop, or returns the value that the loop returned early. -/
private abbrev afterLoop {AM : Type w → Type v} [Monad AM] {AV βa : Type w} (ka : βa → AM AV)
    (r : Option AV × βa) : AM AV :=
  Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)

/-- The relation `R` of two loop values, neither of which has an early return value. -/
private noncomputable def noReturn {CPred : Type w} [CompleteLattice CPred] {CR AV βc βa : Type w}
    (R : βc → βa → CPred) (r : Option CR × βc) (r' : Option AV × βa) : CPred :=
  match r.1, r'.1 with
  | none, none => R r.2 r'.2
  | _, _ => ⊥

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  {ERels₁ : Type u₁} [Monad CM] [Monad AM]
  [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM] [CompleteLattice ERels] [CompleteLattice ERels₁]
  {γ : Concretization CPred APred} {βc βa CR CV AV : Type w}
  [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
  [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) CEPosts AEPosts ERels₁]
  {Q : CV → AV → CPred} {E : ERels} {E₁ : ERels₁}

omit [Heyting CPred] in
private theorem earlyReturn_step {P : CPred} {Y D : βc → βa → CPred}
    {fc : CM (ForInStep (Option CR × βc))} {fa : AM (ForInStep (Option AV × βa))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV} {ka : βa → AM AV} {a : βa}
    (hbody : ⦃P⦄ fc ⪯[γ] fa ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => Y c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => D c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥; E₁⦄)
    (hk : ∀ c a, ⦃D c a⦄ (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃P⦄ fc ⪯[γ] fa ⦃stepPost (noReturn Y) fun r r' => wrp γ
      (Break.runK.match_1 (fun _ => CM CV) r.1 (fun v => kr r v) (fun _ => kc r)) (afterLoop ka r') Q E;
      E₁⦄ := by
  refine ⟨PartialOrder.rel_trans hbody.le_wrp (wrp_mono_post ?_)⟩
  rintro (⟨_ | v, c'⟩ | ⟨_ | v, c'⟩) ra
  · refine iSup_meet_ofProp_le fun a' h => ?_
    subst h
    exact (hk c' a').le_wrp
  · refine iSup_le _ _ fun w => iSup_le _ _ fun v' => iSup_le _ _ fun _ => iSup_le _ _ fun _ =>
      CompleteLattice.ofProp_meet_le fun hw => ?_
    refine PartialOrder.rel_trans meet_le_comm (CompleteLattice.ofProp_meet_le fun h => ?_)
    subst h
    simp only [stepPost, afterLoop, hw]
    exact PartialOrder.rel_trans (meet_le_right _ _) (wrp_pure (Q := Q) w v')
  · refine iSup_meet_ofProp_le fun a' h => ?_
    subst h
    exact PartialOrder.rel_refl
  · exact bot_le _

end

/-! ## The specs -/

/-- The invariant of two loops that run in lockstep. `inv false c a` relates the loop values `c` and `a` before
an iteration, and `inv true c a` relates them after the loop stops. -/
@[spec_invariant_type, simp, grind =, expose]
def LockstepInvariant (βc βa CPred : Type w) := Bool → βc → βa → CPred

namespace RefSpec

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type u}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
  [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
  [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {ERels₁ : Type u₁} [CompleteLattice ERels₁] {opE : ERels → ERels₁}
  {γ : Concretization CPred APred} [PreservesSup' γ.pred] [∀ (α : Type w) [Nonempty α], WPCont (AM α)]

@[distill default+200] theorem forIn_fixLoop {βc βa : Type w}
    [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels₁]
    [EPostsConcretization.OnBind CPred APred (ForInStep βa) βa CEPosts AEPosts opE]
    (inv : LockstepInvariant βc βa CPred)
    {E : ERels}
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : (x : Unit) → (a : βa) → AM (ForInStep βa)}
    (hbody : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield a'⌝
        | .done c' => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done a'⌝; opE E⦄) :
    ⦃inv false cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] (forIn FixLoop.mk ainit fa)
      ⦃fun c a => binderNameHint c (inv true) (binderNameHint a (fc ())
        (binderNameHint a (inv true c) (inv true c a))); E⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  refine Refinement.forIn_fixLoop (Q := inv true) (inv false) (E₁ := opE E)
    (fun _ _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) fun c a =>
    ⟨PartialOrder.rel_trans (hbody c a).le_wrp (wrp_mono_post fun rc ra => ?_)⟩
  cases rc <;> exact iSup_meet_ofProp_le fun _ h => h ▸ PartialOrder.rel_refl

@[distill high] theorem forIn_fixLoop_earlyReturn {ERels₂ : Type u₂} [CompleteLattice ERels₂]
    {opE₁ : ERels₁ → ERels₂} {βc βa CV AV : Type w}
    [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (Option AV × βa) CEPosts AEPosts ERels₁]
    [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) CEPosts AEPosts ERels₂]
    [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV CEPosts AEPosts opE]
    [EPostsConcretization.OnBind CPred APred (ForInStep (Option AV × βa)) (Option AV × βa) CEPosts AEPosts
      opE₁]
    (inv : LockstepInvariant βc βa CPred)
    {Q : CV → AV → CPred} {E : ERels}
    {cinit : βc} {ainit : βa}
    {CR : Type w} {fc : Unit → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    {fa : (x : Unit) → (a : βa) → AM (ForInStep (Option AV × βa))} {ka : βa → AM AV}
    (hbody : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () (none, c)) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥; opE₁ (opE E)⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv true) (binderNameHint a (inv true c) (inv true c a))⦄
        (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃inv false cinit ainit⦄
      (forIn FixLoop.mk (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  simp only [binderNameHint] at hbody hk ⊢
  haveI : Nonempty βa := ⟨ainit⟩
  refine Refinement.bind (Refinement.forIn_fixLoop (γ := γ) (CM := CM) (AM := AM) (noReturn (inv false))
    (Q := fun r r' => wrp γ (Break.runK.match_1 (fun _ => CM CV) r.1 (fun v => kr r v) (fun _ => kc r))
      (afterLoop ka r') Q E)
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fc := fc) (fa := fun x r => fa x r.2)
    (fun _ _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) ?_)
    fun _ _ => ⟨PartialOrder.rel_refl⟩
  rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
  · exact earlyReturn_step (hbody c a) hk
  all_goals exact ⟨bot_le _⟩

end

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'} {A : Type (max w w')}
  {ERels : Type u} {εc : Type w}
  [Monad CM] [Monad AM]
  [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice C]
  [CompleteLattice A]
  [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred A] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] {γ : Concretization CPred APred}

section
variable {ERels₁ : Type u₁} {ERels₂ : Type u₂} [CompleteLattice ERels₁] [CompleteLattice ERels₂]
  {opE : ERels → ERels₁} {opE₁ : ERels₁ → ERels₂} {βc βa CV AV : Type w}
  [EPostsConcretization CPred APred AV C A ERels]
  [EPostsConcretization CPred APred (Option AV × βa) C A ERels₁]
  [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) C A ERels₂]
  [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV C A opE]
  [EPostsConcretization.OnBind CPred APred (ForInStep (Option AV × βa)) (Option AV × βa) C A opE₁]
  {Q : CV → AV → CPred} {E : (εc → AV → CPred) × ERels} {ainit : βa}
  {fa : (x : Unit) → (a : βa) → AM (ForInStep (Option AV × βa))} {ka : βa → AM AV}

/-- The exception relation of a loop under an exit layer: an exit of the concrete loop relates by `F` to
the value that the abstract loop returns early. -/
private noncomputable def exitRel (F : εc → AV → CPred) (e : εc) (r : Option AV × βa) : CPred :=
  match r.1 with
  | none => ⊥
  | some v => F e v

/-- The exception relation `exitRel F` of one step, which stops the abstract loop. -/
private noncomputable def exitStepRel (F : εc → AV → CPred) (e : εc) (ra : ForInStep (Option AV × βa)) :
    CPred :=
  match ra with
  | .done r => exitRel F e r
  | .yield _ => ⊥

/-- The relation `R` of a concrete loop value and an abstract one without an early return value. -/
private noncomputable def noExit (R : βc → βa → CPred) (c : βc) (r : Option AV × βa) : CPred :=
  match r.1 with
  | none => R c r.2
  | some _ => ⊥

omit [Heyting CPred] [CompleteLattice A] [CompleteLattice ERels] [EPostsConcretization CPred APred AV C A ERels]
  [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV C A opE] in
private theorem exit_ePosts_le (k : ForInStep (Option AV × βa) → APred) (Qa : Option AV × βa → APred)
    (Ea : A) (hk : ∀ r, k (.done r) = Qa r) :
    EPostsConcretization.ePosts (CEPosts := (εc → CPred) × C) γ
        ((exitStepRel E.1, opE₁ (opE E.2)) : (εc → ForInStep (Option AV × βa) → CPred) × ERels₂) k Ea ⊑
      EPostsConcretization.ePosts (CEPosts := (εc → CPred) × C) γ
        ((exitRel E.1, opE E.2) : (εc → Option AV × βa → CPred) × ERels₁) Qa Ea := by
  rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
  refine Prod.mk_le _ _ _ (fun e => iSup_le _ _ ?_)
    (EPostsConcretization.OnBind.ePosts_le (opE := opE₁) γ (opE E.2) _ _ Ea)
  rintro (r | r)
  · rw [hk]
    exact le_iSup (fun r => exitRel E.1 e r ⊓ γ.pred (Qa r)) r
  · exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)

private theorem exit_bind {P : CPred} {lc : CM βc} {la : AM (Option AV × βa)} {kc : βc → CM CV}
    (hloop : ⦃P⦄ lc ⪯[γ] la ⦃fun c r => wrp γ (kc c) (afterLoop ka r) Q E;
      ((exitRel E.1, opE E.2) : (εc → Option AV × βa → CPred) × ERels₁)⦄) :
    ⦃P⦄ (lc >>= kc) ⪯[γ] (la >>= afterLoop ka) ⦃Q; E⦄ := by
  refine ⟨PartialOrder.rel_trans hloop.le_wrp (wrp_bind_of_le fun Qa Ea => ?_)⟩
  rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
  refine Prod.mk_le _ _ _ (fun e => iSup_le _ _ ?_)
    (EPostsConcretization.OnBind.ePosts_le (opE := opE) γ E.2 _ _ Ea)
  rintro ⟨_ | v, a⟩
  · exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)
  · refine PartialOrder.rel_trans (PartialOrder.rel_of_eq
      (congrArg (fun p => E.1 e v ⊓ γ.pred p) (MonadicWP.wp_pure_eq v Qa Ea))) ?_
    exact le_iSup (fun v => E.1 e v ⊓ γ.pred (Qa v)) v

omit [Monad CM] [Monad AM] [Heyting CPred] [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] in
private theorem exit_step {P : CPred} {S : ForInStep βc → ForInStep (Option AV × βa) → CPred}
    {F : εc → AV → CPred} {e₂ : ERels₂} {fc : CM (ForInStep βc)} {fa : AM (ForInStep (Option AV × βa))}
    {a : βa}
    (hbody : ⦃P⦄ fc ⪯[γ] fa ⦃S; ((fun e ra => iSup fun v => F e v ⊓ ⌜ra = .done (some v, a)⌝), e₂)⦄) :
    ⦃P⦄ fc ⪯[γ] fa ⦃S; (exitStepRel F, e₂)⦄ := by
  refine ⟨PartialOrder.rel_trans hbody.le_wrp
    (wrp_mono_epost (Prod.mk_le _ _ _ (fun e ra => ?_) PartialOrder.rel_refl))⟩
  refine iSup_meet_ofProp_le fun v h => ?_
  subst h
  exact PartialOrder.rel_refl

omit [Monad CM] [Heyting CPred] [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] in
private theorem noReturn_step {P : CPred} {Y D : βc → βa → CPred} {fc : CM (ForInStep βc)}
    {fa : AM (ForInStep (Option AV × βa))} {kc : βc → CM CV}
    {E₂ : (εc → ForInStep (Option AV × βa) → CPred) × ERels₂}
    (hbody : ⦃P⦄ fc ⪯[γ] fa ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => Y c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => D c' a' ⊓ ⌜ra = .done (none, a')⌝; E₂⦄)
    (hk : ∀ c a, ⦃D c a⦄ (kc c) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃P⦄ fc ⪯[γ] fa ⦃stepPost (noExit Y) fun c r => wrp γ (kc c) (afterLoop ka r) Q E; E₂⦄ := by
  refine ⟨PartialOrder.rel_trans hbody.le_wrp (wrp_mono_post ?_)⟩
  rintro (_ | _) ra <;> refine iSup_meet_ofProp_le fun a' h => ?_ <;> subst h
  · exact (hk _ a').le_wrp
  · exact PartialOrder.rel_refl

variable [MonadTail CM] [MonadTail AM] [PreservesSup' γ.pred] [∀ (α : Type w) [Nonempty α], WPCont (AM α)]
  (inv : LockstepInvariant βc βa CPred) {cinit : βc}

@[distill high-1] theorem forIn_fixLoop_exit
    {fc : Unit → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    (hbody : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv true) (binderNameHint a kc
        (binderNameHint a (inv true c) (inv true c a)))⦄ (kc c) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃inv false cinit ainit⦄ (forIn FixLoop.mk cinit fc >>= kc) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  simp only [binderNameHint] at hbody hk ⊢
  haveI : Nonempty βa := ⟨ainit⟩
  refine exit_bind (Refinement.forIn_fixLoop (noExit (inv false)) (ainit := (none, ainit))
    (fa := fun x r => fa x r.2) exit_ePosts_le ?_)
  rintro c ⟨_ | _, a⟩
  · exact exit_step (noReturn_step (hbody c a) hk)
  · exact ⟨bot_le _⟩

@[distill default+210] theorem forIn_fixLoop_exit_tail [LawfulMonad CM]
    {fc : Unit → βc → CM (ForInStep βc)} {Q : βc → AV → CPred}
    (hbody : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv true) (binderNameHint a (inv true c) (inv true c a))⦄
        (Pure.pure c : CM βc) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃inv false cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ :=
  bind_pure (forIn FixLoop.mk cinit fc) ▸ forIn_fixLoop_exit inv hbody hk

@[distill high+1] theorem forIn_fixLoop_exit_earlyReturn {CR : Type w}
    {fc : Unit → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    (hbody : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () (none, c)) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv true) (binderNameHint a (inv true c) (inv true c a))⦄
        (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃inv false cinit ainit⦄
      (forIn FixLoop.mk (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  simp only [binderNameHint] at hbody hk ⊢
  haveI : Nonempty βa := ⟨ainit⟩
  refine exit_bind (Refinement.forIn_fixLoop (noReturn (inv false)) (cinit := (none, cinit))
    (ainit := (none, ainit)) (fa := fun x r => fa x r.2) exit_ePosts_le ?_)
  rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
  · exact exit_step (earlyReturn_step (hbody c a) hk)
  all_goals exact ⟨bot_le _⟩

end

end

/-! ## Loops over a collection

The specs for a collection `xs : ρ` with an instance `PureForIn`, such as a list, an array or a range. The
abstract loop runs over a collection `xs' : ρ` with the same elements. -/

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {ρ : Type uρ} {α : Type uα}
  [Monad CM] [Monad AM] [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred]
  [ForIn Id ρ α] [ForIn CM ρ α] [PureForIn CM ρ α] [ForIn AM ρ α] [PureForIn AM ρ α]
  {γ : Concretization CPred APred} {βc βa CV AV : Type w} (inv : Invariant α βc (βa → CPred))
  {xs xs' : ρ} {cinit : βc} {ainit : βa} {Q : CV → AV → CPred} {ka : βa → AM AV}

section
variable {CEPosts AEPosts : Type w'} {ERels : Type u} {ERels₁ : Type u₁}
  [CompleteLattice CEPosts] [CompleteLattice AEPosts] [CompleteLattice ERels] [CompleteLattice ERels₁]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM] {opE : ERels → ERels₁} {E : ERels}

@[distill default+195] theorem forIn_pure
    [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels₁]
    [EPostsConcretization.OnBind CPred APred (ForInStep βa) βa CEPosts AEPosts opE]
    {fc : α → βc → CM (ForInStep βc)} {fa : (x : α) → (a : βa) → AM (ForInStep βa)}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) x c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint x fc <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur c) ⪯[γ] (fa x a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield a'⌝
        | .done c' => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done a'⌝; opE E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄ (forIn xs cinit fc) ⪯[γ]
      (forIn xs' ainit fa)
      ⦃fun c a => binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a)); E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody ⊢
  rw [PureForIn.forIn_eq (m := CM) xs, PureForIn.forIn_eq (m := AM) xs]
  refine (Refinement.forIn_list (γ := γ) (CM := CM) (AM := AM) (Q := inv (ForIn.toList xs) []) inv
    (E := E) (E₁ := opE E) (fun _ _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) (fun pref cur suff h c a => ?_)
    fun _ _ => PartialOrder.rel_refl).le_wrp
  refine ⟨PartialOrder.rel_trans (of_element (hbody pref cur suff h cur c a)).le_wrp
    (wrp_mono_post fun rc ra => ?_)⟩
  cases rc <;> exact iSup_meet_ofProp_le fun _ h => h ▸ PartialOrder.rel_refl

@[distill high-10] theorem forIn_pure_earlyReturn {ERels₂ : Type u₂} [CompleteLattice ERels₂]
    {opE₁ : ERels₁ → ERels₂}
    [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (Option AV × βa) CEPosts AEPosts ERels₁]
    [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) CEPosts AEPosts ERels₂]
    [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV CEPosts AEPosts opE]
    [EPostsConcretization.OnBind CPred APred (ForInStep (Option AV × βa)) (Option AV × βa) CEPosts AEPosts
      opE₁]
    {CR : Type w} {fc : α → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    {fa : (x : α) → (a : βa) → AM (ForInStep (Option AV × βa))}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) x c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint x fc <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur (none, c)) ⪯[γ] (fa x a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥; opE₁ (opE E)⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a))⦄ (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn xs (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn xs' (none, ainit) (fun x r =>
        binderNameHint x fa <| binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody hk ⊢
  rw [PureForIn.forIn_eq (m := CM) xs, PureForIn.forIn_eq (m := AM) xs]
  refine (Refinement.bind (Refinement.forIn_list (γ := γ) (CM := CM) (AM := AM)
    (fun pref suff => noReturn (inv pref suff))
    (Q := fun r r' => wrp γ (Break.runK.match_1 (fun _ => CM CV) r.1 (fun v => kr r v) (fun _ => kc r))
      (afterLoop ka r') Q E)
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fc := fc) (fa := fun x r => fa x r.2)
    (fun _ _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) ?_ ?_)
    fun _ _ => ⟨PartialOrder.rel_refl⟩).le_wrp
  · rintro pref cur suff h ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact earlyReturn_step (of_element (hbody pref cur suff h cur c a)) hk
    all_goals exact ⟨bot_le _⟩
  · rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact (hk c a).le_wrp
    all_goals exact bot_le _

end

section
variable {C : Type w'} {A : Type (max w w')} {ERels : Type u} {ERels₁ : Type u₁} {ERels₂ : Type u₂}
  {εc : Type w} [CompleteLattice C] [CompleteLattice A] [CompleteLattice ERels] [CompleteLattice ERels₁]
  [CompleteLattice ERels₂]
  [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred A] [MonadicWP.IsDistrib AM] {opE : ERels → ERels₁} {opE₁ : ERels₁ → ERels₂}
  [EPostsConcretization CPred APred AV C A ERels]
  [EPostsConcretization CPred APred (Option AV × βa) C A ERels₁]
  [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) C A ERels₂]
  [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV C A opE]
  [EPostsConcretization.OnBind CPred APred (ForInStep (Option AV × βa)) (Option AV × βa) C A opE₁]
  {E : (εc → AV → CPred) × ERels} {fa : (x : α) → (a : βa) → AM (ForInStep (Option AV × βa))}

@[distill high-11] theorem forIn_pure_exit {fc : α → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) x c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint x fc <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur c) ⪯[γ] (fa x a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a kc
        (binderNameHint a (inv (ForIn.toList xs) [] c) (inv (ForIn.toList xs) [] c a)))⦄
        (kc c) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn xs cinit fc >>= kc) ⪯[γ]
      (forIn xs' (none, ainit) (fun x r =>
        binderNameHint x fa <| binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody hk ⊢
  rw [PureForIn.forIn_eq (m := CM) xs, PureForIn.forIn_eq (m := AM) xs]
  refine (exit_bind (Refinement.forIn_list (fun pref suff => noExit (inv pref suff)) (ainit := (none, ainit))
    (fa := fun x r => fa x r.2) exit_ePosts_le ?_ ?_)).le_wrp
  · rintro pref cur suff h c ⟨_ | _, a⟩
    · exact exit_step (noReturn_step (of_element (hbody pref cur suff h cur c a)) hk)
    · exact ⟨bot_le _⟩
  · rintro c ⟨_ | _, a⟩
    · exact (hk c a).le_wrp
    · exact bot_le _

@[distill default+210] theorem forIn_pure_exit_tail [LawfulMonad CM] {fc : α → βc → CM (ForInStep βc)}
    {Q : βc → AV → CPred}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) x c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint x fc <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur c) ⪯[γ] (fa x a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a))⦄ (Pure.pure c : CM βc) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn xs cinit fc) ⪯[γ]
      (forIn xs' (none, ainit) (fun x r =>
        binderNameHint x fa <| binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ :=
  bind_pure (forIn xs cinit fc) ▸ forIn_pure_exit inv hbody hk

@[distill high-9] theorem forIn_pure_exit_earlyReturn {CR : Type w}
    {fc : α → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) x c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint x fc <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur (none, c)) ⪯[γ] (fa x a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a))⦄ (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn xs (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn xs' (none, ainit) (fun x r =>
        binderNameHint x fa <| binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody hk ⊢
  rw [PureForIn.forIn_eq (m := CM) xs, PureForIn.forIn_eq (m := AM) xs]
  refine (exit_bind (Refinement.forIn_list (fun pref suff => noReturn (inv pref suff))
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fa := fun x r => fa x r.2) exit_ePosts_le ?_ ?_)).le_wrp
  · rintro pref cur suff h ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact exit_step (earlyReturn_step (of_element (hbody pref cur suff h cur c a)) hk)
    all_goals exact ⟨bot_le _⟩
  · rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact (hk c a).le_wrp
    all_goals exact bot_le _

end

end

/-! ## Loops over a collection with membership proofs

The specs of `for h : x in xs`, for a collection with an instance `PureForIn'`. The abstract body takes the
proof `hx : x ∈ xs'` for its own collection. -/

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {ρ : Type uρ} {α : Type uα}
  [Monad CM] [Monad AM] [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred]
  {d : Membership α ρ} [ForIn Id ρ α] [LawfulMemForInId ρ α] [ForIn' CM ρ α d] [PureForIn' CM ρ α]
  [ForIn' AM ρ α d] [PureForIn' AM ρ α]
  {γ : Concretization CPred APred} {βc βa CV AV : Type w} (inv : Invariant α βc (βa → CPred))
  {xs xs' : ρ} {cinit : βc} {ainit : βa} {Q : CV → AV → CPred} {ka : βa → AM AV}

section
variable {CEPosts AEPosts : Type w'} {ERels : Type u} {ERels₁ : Type u₁}
  [CompleteLattice CEPosts] [CompleteLattice AEPosts] [CompleteLattice ERels] [CompleteLattice ERels₁]
  [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM] {opE : ERels → ERels₁} {E : ERels}

@[distill default+195] theorem forIn'_pure
    [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels₁]
    [EPostsConcretization.OnBind CPred APred (ForInStep βa) βa CEPosts AEPosts opE]
    {fc : (x : α) → x ∈ xs → βc → CM (ForInStep βc)} {fa : (x : α) → x ∈ xs' → (a : βa) → AM (ForInStep βa)}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) (hcur : cur ∈ xs) x
      (hx : x ∈ xs') c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint hcur (fc cur) <| binderNameHint x fc <| binderNameHint hx (fc cur) <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur hcur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur hcur c) ⪯[γ] (fa x hx a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield a'⌝
        | .done c' => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done a'⌝; opE E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄ (forIn' xs cinit fc) ⪯[γ]
      (forIn' xs' ainit fa)
      ⦃fun c a => binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a)); E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody ⊢
  rw [PureForIn'.forIn'_eq (m := CM) xs, PureForIn'.forIn'_eq (m := AM) xs]
  refine (Refinement.forIn'_list (γ := γ) (CM := CM) (AM := AM) (Q := inv (ForIn.toList xs) []) inv
    (E := E) (E₁ := opE E) (fun _ _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) (fun pref cur suff h hcur c a => ?_)
    fun _ _ => PartialOrder.rel_refl).le_wrp
  refine ⟨PartialOrder.rel_trans (of_element (hbody pref cur suff h _ cur (LawfulMemForInId.mem_toList_iff.mp hcur) c a)).le_wrp
    (wrp_mono_post fun rc ra => ?_)⟩
  cases rc <;> exact iSup_meet_ofProp_le fun _ h => h ▸ PartialOrder.rel_refl

@[distill high-10] theorem forIn'_pure_earlyReturn {ERels₂ : Type u₂} [CompleteLattice ERels₂]
    {opE₁ : ERels₁ → ERels₂}
    [EPostsConcretization CPred APred AV CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (Option AV × βa) CEPosts AEPosts ERels₁]
    [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) CEPosts AEPosts ERels₂]
    [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV CEPosts AEPosts opE]
    [EPostsConcretization.OnBind CPred APred (ForInStep (Option AV × βa)) (Option AV × βa) CEPosts AEPosts
      opE₁]
    {CR : Type w} {fc : (x : α) → x ∈ xs → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    {fa : (x : α) → x ∈ xs' → (a : βa) → AM (ForInStep (Option AV × βa))}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) (hcur : cur ∈ xs) x
      (hx : x ∈ xs') c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint hcur (fc cur) <| binderNameHint x fc <| binderNameHint hx (fc cur) <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur hcur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur hcur (none, c)) ⪯[γ] (fa x hx a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥; opE₁ (opE E)⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a))⦄ (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn' xs (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn' xs' (none, ainit) (fun x hx r =>
        binderNameHint x fa <| binderNameHint hx (fa x) <| binderNameHint r (fa x hx) (fa x hx r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody hk ⊢
  rw [PureForIn'.forIn'_eq (m := CM) xs, PureForIn'.forIn'_eq (m := AM) xs]
  refine (Refinement.bind (Refinement.forIn'_list (γ := γ) (CM := CM) (AM := AM)
    (fun pref suff => noReturn (inv pref suff))
    (Q := fun r r' => wrp γ (Break.runK.match_1 (fun _ => CM CV) r.1 (fun v => kr r v) (fun _ => kc r))
      (afterLoop ka r') Q E)
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fc := fun x hx => fc x (LawfulMemForInId.mem_toList_iff.mp hx)) (fa := fun x hx r => fa x (LawfulMemForInId.mem_toList_iff.mp hx) r.2)
    (fun _ _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) ?_ ?_)
    fun _ _ => ⟨PartialOrder.rel_refl⟩).le_wrp
  · rintro pref cur suff h hcur ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact earlyReturn_step (of_element (hbody pref cur suff h _ cur (LawfulMemForInId.mem_toList_iff.mp hcur) c a)) hk
    all_goals exact ⟨bot_le _⟩
  · rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact (hk c a).le_wrp
    all_goals exact bot_le _

end

section
variable {C : Type w'} {A : Type (max w w')} {ERels : Type u} {ERels₁ : Type u₁} {ERels₂ : Type u₂}
  {εc : Type w} [CompleteLattice C] [CompleteLattice A] [CompleteLattice ERels] [CompleteLattice ERels₁]
  [CompleteLattice ERels₂]
  [MonadicWP CM CPred ((εc → CPred) × C)] [MonadicWP.IsLaxDistrib CM]
  [MonadicWP AM APred A] [MonadicWP.IsDistrib AM] {opE : ERels → ERels₁} {opE₁ : ERels₁ → ERels₂}
  [EPostsConcretization CPred APred AV C A ERels]
  [EPostsConcretization CPred APred (Option AV × βa) C A ERels₁]
  [EPostsConcretization CPred APred (ForInStep (Option AV × βa)) C A ERels₂]
  [EPostsConcretization.OnBind CPred APred (Option AV × βa) AV C A opE]
  [EPostsConcretization.OnBind CPred APred (ForInStep (Option AV × βa)) (Option AV × βa) C A opE₁]
  {E : (εc → AV → CPred) × ERels} {fa : (x : α) → x ∈ xs' → (a : βa) → AM (ForInStep (Option AV × βa))}

@[distill high-11] theorem forIn'_pure_exit {fc : (x : α) → x ∈ xs → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) (hcur : cur ∈ xs) x
      (hx : x ∈ xs') c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint hcur (fc cur) <| binderNameHint x fc <| binderNameHint hx (fc cur) <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur hcur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur hcur c) ⪯[γ] (fa x hx a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a kc
        (binderNameHint a (inv (ForIn.toList xs) [] c) (inv (ForIn.toList xs) [] c a)))⦄
        (kc c) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn' xs cinit fc >>= kc) ⪯[γ]
      (forIn' xs' (none, ainit) (fun x hx r =>
        binderNameHint x fa <| binderNameHint hx (fa x) <| binderNameHint r (fa x hx) (fa x hx r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody hk ⊢
  rw [PureForIn'.forIn'_eq (m := CM) xs, PureForIn'.forIn'_eq (m := AM) xs]
  refine (exit_bind (Refinement.forIn'_list (fun pref suff => noExit (inv pref suff)) (ainit := (none, ainit))
    (fa := fun x hx r => fa x (LawfulMemForInId.mem_toList_iff.mp hx) r.2) exit_ePosts_le ?_ ?_)).le_wrp
  · rintro pref cur suff h hcur c ⟨_ | _, a⟩
    · exact exit_step (noReturn_step (of_element (hbody pref cur suff h _ cur (LawfulMemForInId.mem_toList_iff.mp hcur) c a)) hk)
    · exact ⟨bot_le _⟩
  · rintro c ⟨_ | _, a⟩
    · exact (hk c a).le_wrp
    · exact bot_le _

@[distill default+210] theorem forIn'_pure_exit_tail [LawfulMonad CM] {fc : (x : α) → x ∈ xs → βc → CM (ForInStep βc)}
    {Q : βc → AV → CPred}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) (hcur : cur ∈ xs) x
      (hx : x ∈ xs') c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint hcur (fc cur) <| binderNameHint x fc <| binderNameHint hx (fc cur) <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur hcur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur hcur c) ⪯[γ] (fa x hx a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a))⦄ (Pure.pure c : CM βc) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn' xs cinit fc) ⪯[γ]
      (forIn' xs' (none, ainit) (fun x hx r =>
        binderNameHint x fa <| binderNameHint hx (fa x) <| binderNameHint r (fa x hx) (fa x hx r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ :=
  bind_pure (forIn' xs cinit fc) ▸ forIn'_pure_exit inv hbody hk

@[distill high-9] theorem forIn'_pure_exit_earlyReturn {CR : Type w}
    {fc : (x : α) → x ∈ xs → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    (hbody : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) (hcur : cur ∈ xs) x
      (hx : x ∈ xs') c a,
      ⦃binderNameHint pref inv <| binderNameHint suff (inv pref) <| binderNameHint cur fc <|
        binderNameHint hcur (fc cur) <| binderNameHint x fc <| binderNameHint hx (fc cur) <| binderNameHint c (inv pref (cur :: suff)) <| binderNameHint a (fc cur hcur) <|
        binderNameHint a (inv pref (cur :: suff) c) <|
        ⌜PureRefinement cur x True Eq⌝ ⊓ inv pref (cur :: suff) c a⦄ (fc cur hcur (none, c)) ⪯[γ] (fa x hx a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv (pref ++ [cur]) suff c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv (ForIn.toList xs) [] c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : βc) (a : βa),
      ⦃binderNameHint c (inv (ForIn.toList xs) []) (binderNameHint a (inv (ForIn.toList xs) [] c)
        (inv (ForIn.toList xs) [] c a))⦄ (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃⌜PureRefinement xs xs' True Eq⌝ ⊓ inv [] (ForIn.toList xs) cinit ainit⦄
      (forIn' xs (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn' xs' (none, ainit) (fun x hx r =>
        binderNameHint x fa <| binderNameHint hx (fa x) <| binderNameHint r (fa x hx) (fa x hx r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  refine ⟨CompleteLattice.ofProp_meet_le fun hxs => ?_⟩
  cases hxs.rel
  simp only [binderNameHint] at hbody hk ⊢
  rw [PureForIn'.forIn'_eq (m := CM) xs, PureForIn'.forIn'_eq (m := AM) xs]
  refine (exit_bind (Refinement.forIn'_list (fun pref suff => noReturn (inv pref suff))
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fa := fun x hx r => fa x (LawfulMemForInId.mem_toList_iff.mp hx) r.2) exit_ePosts_le ?_ ?_)).le_wrp
  · rintro pref cur suff h hcur ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact exit_step (earlyReturn_step (of_element (hbody pref cur suff h _ cur (LawfulMemForInId.mem_toList_iff.mp hcur) c a)) hk)
    all_goals exact ⟨bot_le _⟩
  · rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
    · exact (hk c a).le_wrp
    all_goals exact bot_le _

end

end

end RefSpec

end Distillery
