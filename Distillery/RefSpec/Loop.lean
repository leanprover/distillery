module

public import Distillery.FixLoop.Basic
public import Distillery.Refinement.Basic
public import Distillery.PureRefinement.Basic
public import Distillery.Tactic.Distill.Shim

/-!
# Refinement specs of `FixLoop` loops

The specs relate a concrete `FixLoop` loop to an abstract `FixLoop` loop under every concretization
`γ` with `PreservesSup' γ.pred`. The loops run in lockstep: both bodies continue or both stop. The
invariant `inv : LockstepInvariant βc βa CPred` relates the concrete loop value `c` to the abstract loop
value `a`. The assertion `inv false c a` holds before each iteration, and `inv true c a` holds after the
loop. The user states `inv` in the `invariants` section of `distill`.

Example. For `forIn FixLoop.mk 0 fun _ c => if c = n then pure (.done c) else pure (.yield (c + 1))` and
the invariant `fun _ c i _ => PureRefinement c i True Eq`, the abstract initial value is `0`, and the
condition `c = n` becomes `i = n`.

The post of a body matches on the concrete step, and `distill` synthesizes the abstract step `ra` from
the equation `ra = .yield a'` or `ra = .done a'`. The specs bind `c` and `a` at the types `Whole βc` and
`Whole βa`, so a loop with the variables `i` and `s` runs with one loop value `c`. Its body starts with
`have i := c.1; have s := c.2`, and the abstract body gets `have i := a.1; have s := a.2`.

Two questions determine the spec. The first is whether the loop has a `return`. The `do` elaborator then
matches on the returned value after the loop with `Break.runK.match_1`, and the spec has this match in its
program. The second is whether the outermost exception layer of the concrete stack is an exit layer, which
has no counterpart in the abstract stack. A `throw` of the concrete body then becomes a `return` of the
abstract loop, and the exit relation of the goal gives the returned value.

|             | no exit layer                        | exit layer                                |
|-------------|--------------------------------------|-------------------------------------------|
| no `return` | `RefSpec.forIn_fixLoop`              | `RefSpec.forIn_fixLoop_exit`              |
| `return`    | `RefSpec.forIn_fixLoop_earlyReturn`  | `RefSpec.forIn_fixLoop_exit_earlyReturn`  |

`RefSpec.forIn_fixLoop_exit` applies to `forIn FixLoop.mk i f >>= k`. For a loop `l` that is the last
statement, `RefSpec.forIn_fixLoop_exit_tail` rewrites `l` to `l >>= pure`.

`Refinement.forIn_fixLoop` is the law of fixpoint induction behind the specs.
-/

public section

open Std.WP Lean.Order

namespace Distillery

universe u u₁ u₂ v w w'

theorem Refinement.forIn_fixLoop {CM AM : Type w → Type v} {CPred APred : Type w}
    {CEPosts AEPosts : Type w'} {ERels : Type u} {ERels₁ : Type u₁}
    [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
    [CompleteLattice CPred] [Heyting CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
    [CompleteLattice AEPosts]
    [MonadicWP CM CPred CEPosts] [MonadicWP.IsLaxDistrib CM] [MonadicWP AM APred AEPosts]
    [MonadicWP.IsDistrib AM] [CompleteLattice ERels] [CompleteLattice ERels₁]
    {γ : Concretization CPred APred} [PreservesSup' γ.pred]
    {βc βa : Type w} [Nonempty βa] [WPCont (AM βa)]
    [EPostsConcretization CPred APred βa CEPosts AEPosts ERels]
    [EPostsConcretization CPred APred (ForInStep βa) CEPosts AEPosts ERels₁]
    (R : βc → βa → CPred) {Q : βc → βa → CPred} {E : ERels} {E₁ : ERels₁}
    {cinit : βc} {ainit : βa}
    {fc : Unit → βc → CM (ForInStep βc)} {fa : Unit → βa → AM (ForInStep βa)}
    (hE : ∀ (Qa k : βa → APred) (Ea : AEPosts),
      EPostsConcretization.ePosts (CEPosts := CEPosts) γ E₁
          (fun ra : ForInStep βa => match ra with | .done a => Qa a | .yield a => k a) Ea ⊑
        EPostsConcretization.ePosts (CEPosts := CEPosts) γ E Qa Ea)
    (hbody : ∀ c a, ⦃R c a⦄ (fc () c) ⪯[γ] (fa () a) ⦃fun rc ra => match rc, ra with
        | .yield c, .yield a => R c a
        | .done c, .done a => Q c a
        | _, _ => ⊥; E₁⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] (forIn FixLoop.mk ainit fa) ⦃Q; E⦄ := by
  refine FixLoop.forIn_induct fa
    (fun g => ∀ c a, ⦃R c a⦄ (forIn FixLoop.mk c fc) ⪯[γ] (g a) ⦃Q; E⦄)
    (admissible_pi _ fun c => admissible_pi_apply _ fun a =>
      Refinement.admissible _ _ _ _)
    (fun g ih c a => ?_) cinit ainit
  rw [FixLoop.forIn_eq, FixLoop.step]
  refine ⟨PartialOrder.rel_trans (hbody c a).le_wrp (PartialOrder.rel_trans
    (wrp_mono_post fun rc ra => ?_) (wrp_bind_of_le (E₁ := E₁) fun Qa Ea => ?_))⟩
  · cases rc <;> cases ra
    · exact wrp_pure (CM := CM) (AM := AM) (AV := βa) (E := E) _ _
    · exact bot_le _
    · exact bot_le _
    · exact (ih _ _).le_wrp
  · refine PartialOrder.rel_trans (PartialOrder.rel_of_eq ?_) (hE Qa (fun a => wp (g a) Qa Ea) Ea)
    congr 1
    funext ra
    cases ra
    · exact MonadicWP.wp_pure_eq _ _ _
    · rfl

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
    (hbody : ∀ (c : Whole βc) (a : Whole βa),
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
    (fun _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) fun c a =>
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
    (hbody : ∀ (c : Whole βc) (a : Whole βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () (none, c)) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield (none, c') => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done (none, c') => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done (none, a')⌝
        | .done (some v, c') => iSup fun w => iSup fun v' => iSup fun P => iSup fun R =>
          ⌜kr (some v, c') v = Pure.pure w⌝ ⊓
            (⌜PureRefinement w v' P R⌝ ⊓ ⌜P⌝ ⊓ Q w v' ⊓ ⌜ra = .done (some v', a)⌝)
        | .yield (some _, _) => ⊥; opE₁ (opE E)⦄)
    (hk : ∀ (c : Whole βc) (a : Whole βa),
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
  let kc' : Option CR × βc → CM CV := fun s =>
    Break.runK.match_1 (fun _ => CM CV) s.1 (fun v => kr s v) (fun _ => kc s)
  let ka' : Option AV × βa → AM AV := fun r =>
    Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)
  refine Refinement.bind (Refinement.forIn_fixLoop (γ := γ) (CM := CM) (AM := AM)
    (fun r r' => match r.1, r'.1 with
      | none, none => inv false r.2 r'.2
      | _, _ => ⊥)
    (Q := fun r r' => wrp γ (kc' r) (ka' r') Q E)
    (cinit := (none, cinit)) (ainit := (none, ainit)) (fc := fc) (fa := fun x r => fa x r.2)
    (fun _ _ _ => EPostsConcretization.OnBind.ePosts_le ..) ?_)
    fun _ _ => ⟨PartialOrder.rel_refl⟩
  rintro ⟨_ | _, c⟩ ⟨_ | _, a⟩
  · refine ⟨PartialOrder.rel_trans (hbody c a).le_wrp (wrp_mono_post ?_)⟩
    rintro (⟨_ | v, c'⟩ | ⟨_ | v, c'⟩) ra
    · refine iSup_meet_ofProp_le fun a' h => ?_
      subst h
      exact (hk c' a').le_wrp
    · refine iSup_le _ _ fun w => iSup_le _ _ fun v' => iSup_le _ _ fun _ => iSup_le _ _ fun _ =>
        CompleteLattice.ofProp_meet_le fun hw => ?_
      refine PartialOrder.rel_trans meet_le_comm (CompleteLattice.ofProp_meet_le fun h => ?_)
      subst h
      simp only [kc', ka', hw]
      exact PartialOrder.rel_trans (meet_le_right _ _) (wrp_pure (Q := Q) w v')
    · refine iSup_meet_ofProp_le fun a' h => ?_
      subst h
      exact PartialOrder.rel_refl
    · exact bot_le _
  all_goals exact ⟨bot_le _⟩

end

section
variable {CM AM : Type w → Type v} {CPred APred : Type w} {C : Type w'} {A : Type (max w w')}
  {ERels : Type u} {εc : Type w}
  [Monad CM] [MonadTail CM] [Monad AM] [MonadTail AM]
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

private theorem forIn_bind_exit [PreservesSup' γ.pred] [∀ (α : Type w) [Nonempty α], WPCont (AM α)]
    (R : βc → βa → CPred) {cinit : βc} {fc : Unit → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    (hbody : ∀ c a, ⦃R c a⦄ (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc, ra with
        | .yield c, .yield (none, a) => R c a
        | .done c, .done r => wrp γ (kc c)
            (Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)) Q E
        | _, _ => ⊥;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄) :
    ⦃R cinit ainit⦄ (forIn FixLoop.mk cinit fc >>= kc) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => fa x r.2) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)) ⦃Q; E⦄ := by
  haveI : Nonempty βa := ⟨ainit⟩
  let ka' : Option AV × βa → AM AV := fun r =>
    Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2)
  let X : εc → Option AV × βa → CPred := fun e r => match r.1 with
    | none => ⊥
    | some v => E.1 e v
  have hloop := Refinement.forIn_fixLoop (γ := γ) (CM := CM) (AM := AM)
    (fun c (r : Option AV × βa) => match r.1 with
      | none => R c r.2
      | some _ => ⊥)
    (Q := fun c r => wrp γ (kc c) (ka' r) Q E) (E := (X, opE E.2))
    (E₁ := ((fun e ra => match ra with
      | .done r => X e r
      | .yield _ => ⊥), opE₁ (opE E.2)))
    (cinit := cinit) (ainit := (none, ainit)) (fc := fc) (fa := fun x r => fa x r.2) ?_ ?_
  · refine ⟨PartialOrder.rel_trans hloop.le_wrp (wrp_bind_of_le fun Qa Ea => ?_)⟩
    rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
    refine Prod.mk_le _ _ _ (fun e => iSup_le _ _ ?_)
      (EPostsConcretization.OnBind.ePosts_le (opE := opE) γ E.2 _ _ Ea)
    rintro ⟨_ | v, a⟩
    · exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)
    · refine PartialOrder.rel_trans (PartialOrder.rel_of_eq
        (congrArg (fun p => E.1 e v ⊓ γ.pred p) (MonadicWP.wp_pure_eq v Qa Ea))) ?_
      exact le_iSup (fun v => E.1 e v ⊓ γ.pred (Qa v)) v
  · intro Qa k Ea
    rw [EPostsConcretization.ePosts_cons_exit, EPostsConcretization.ePosts_cons_exit]
    refine Prod.mk_le _ _ _ (fun e => iSup_le _ _ ?_)
      (EPostsConcretization.OnBind.ePosts_le (opE := opE₁) γ (opE E.2) _ _ Ea)
    rintro (r | r)
    · exact le_iSup (fun r => X e r ⊓ γ.pred (Qa r)) r
    · exact PartialOrder.rel_trans (meet_le_left _ _) (bot_le _)
  · rintro c ⟨_ | _, a⟩
    · refine ⟨PartialOrder.rel_trans (hbody c a).le_wrp
        (PartialOrder.rel_trans (wrp_mono_post ?_) (wrp_mono_epost ?_))⟩
      · rintro (_ | _) (_ | ⟨_ | _, _⟩) <;> first | exact PartialOrder.rel_refl | exact bot_le _
      · refine Prod.mk_le _ _ _ (fun e ra => ?_) PartialOrder.rel_refl
        refine iSup_meet_ofProp_le fun v h => ?_
        subst h
        exact PartialOrder.rel_refl
    · exact ⟨bot_le _⟩

variable [PreservesSup' γ.pred] [∀ (α : Type w) [Nonempty α], WPCont (AM α)]
  (inv : LockstepInvariant βc βa CPred) {cinit : βc}

@[distill high-1] theorem forIn_fixLoop_exit
    {fc : Unit → βc → CM (ForInStep βc)} {kc : βc → CM CV}
    (hbody : ∀ (c : Whole βc) (a : Whole βa),
      ⦃binderNameHint c (inv false) (binderNameHint a (fc ())
        (binderNameHint a (inv false c) (inv false c a)))⦄ (fc () c) ⪯[γ] (fa () a)
      ⦃fun rc ra => match rc with
        | .yield c' => iSup fun a' => inv false c' a' ⊓ ⌜ra = .yield (none, a')⌝
        | .done c' => iSup fun a' => inv true c' a' ⊓ ⌜ra = .done (none, a')⌝;
       ((fun e ra => iSup fun v => E.1 e v ⊓ ⌜ra = .done (some v, a)⌝), opE₁ (opE E.2))⦄)
    (hk : ∀ (c : Whole βc) (a : Whole βa),
      ⦃binderNameHint c (inv true) (binderNameHint a kc
        (binderNameHint a (inv true c) (inv true c a)))⦄ (kc c) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃inv false cinit ainit⦄ (forIn FixLoop.mk cinit fc >>= kc) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  simp only [binderNameHint] at hbody hk ⊢
  refine forIn_bind_exit (AM := AM) (γ := γ) (inv false) fun c a =>
    ⟨PartialOrder.rel_trans (hbody c a).le_wrp (wrp_mono_post ?_)⟩
  rintro (_ | _) ra <;> refine iSup_meet_ofProp_le fun a' h => ?_ <;> subst h
  · exact (hk _ a').le_wrp
  · exact PartialOrder.rel_refl

@[distill high+1] theorem forIn_fixLoop_exit_earlyReturn {CR : Type w}
    {fc : Unit → Option CR × βc → CM (ForInStep (Option CR × βc))}
    {kr : Option CR × βc → CR → CM CV} {kc : Option CR × βc → CM CV}
    (hbody : ∀ (c : Whole βc) (a : Whole βa),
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
    (hk : ∀ (c : Whole βc) (a : Whole βa),
      ⦃binderNameHint c (inv true) (binderNameHint a (inv true c) (inv true c a))⦄
        (kc (none, c)) ⪯[γ] (ka a) ⦃Q; E⦄) :
    ⦃inv false cinit ainit⦄
      (forIn FixLoop.mk (none, cinit) fc >>= fun s =>
        Break.runK.match_1 (fun _ => CM CV) s.fst (fun v => kr s v) (fun _ => kc s)) ⪯[γ]
      (forIn FixLoop.mk (none, ainit) (fun x r => binderNameHint r (fa x) (fa x r.2)) >>= fun r =>
        Break.runK.match_1 (fun _ => AM AV) r.1 (fun v => Pure.pure v) (fun _ => ka r.2))
      ⦃Q; E⦄ := by
  simp only [binderNameHint] at hbody hk ⊢
  refine forIn_bind_exit (AM := AM) (γ := γ) (cinit := (none, cinit))
    (fun (r : Option CR × βc) a => match r.1 with
    | none => inv false r.2 a
    | some _ => ⊥) ?_
  rintro ⟨_ | _, c⟩ a
  · refine ⟨PartialOrder.rel_trans (hbody c a).le_wrp (wrp_mono_post ?_)⟩
    rintro (⟨_ | v, c'⟩ | ⟨_ | v, c'⟩) ra
    · refine iSup_meet_ofProp_le fun a' h => ?_
      subst h
      exact (hk c' a').le_wrp
    · refine iSup_le _ _ fun w => iSup_le _ _ fun v' => iSup_le _ _ fun _ => iSup_le _ _ fun _ =>
        CompleteLattice.ofProp_meet_le fun hw => ?_
      refine PartialOrder.rel_trans meet_le_comm (CompleteLattice.ofProp_meet_le fun h => ?_)
      subst h
      simp only [hw]
      exact PartialOrder.rel_trans (meet_le_right _ _) (wrp_pure (Q := Q) w v')
    · refine iSup_meet_ofProp_le fun a' h => ?_
      subst h
      exact PartialOrder.rel_refl
    · exact bot_le _
  · exact ⟨bot_le _⟩

end

omit [Monad AM] [MonadTail AM] [Heyting CPred] [MonadicWP.IsLaxDistrib CM] [MonadicWP.IsDistrib AM] in
@[distill default+210] theorem forIn_fixLoop_exit_tail [LawfulMonad CM] {βc AV : Type w}
    [EPostsConcretization CPred APred AV C A ERels] {Q : βc → AV → CPred} {E : (εc → AV → CPred) × ERels}
    {cinit : βc} {fc : Unit → βc → CM (ForInStep βc)} {a : AM AV} :
    ⦃wrp γ (forIn FixLoop.mk cinit fc >>= Pure.pure) a Q E⦄ (forIn FixLoop.mk cinit fc) ⪯[γ] a ⦃Q; E⦄ := by
  rw [bind_pure]
  exact ⟨PartialOrder.rel_refl⟩

end

end RefSpec

end Distillery
