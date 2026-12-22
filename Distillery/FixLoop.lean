import Distillery.Demonic.Order
import Init.Internal.Order.MonadTail
import Std.WP.Triple.SpecLemmas

/-!
# Loops as least fixed points

`FixLoop` is the collection of a loop that runs until its body breaks. Its `ForIn` instance is the
least fixed point of one iteration, so `do` notation with `let mut`, `break` and `continue` works
over it as over `Lean.Loop`, and fixpoint induction applies to the loop. The macros `repeat'` and
`while'` are `repeat` and `while` over `FixLoop`:

```
do
  let mut i := 0
  while' i < n do
    i := i + 1
```

elaborates to `forIn FixLoop.mk 0 fun _ i => if i < n then … pure (.yield (i + 1)) else pure (.done i)`.
`FixLoop.forIn_eq` unfolds one iteration, as `Lean.Loop.forIn_eq_of_monadTail` does for `repeat`.
`FixLoop.wp_forIn_eq` unfolds one iteration under `wp`.
`Spec.forIn_fixLoop` is the `vcgen` specification of the loop, with an invariant and a
measure as for `repeat`.
-/

open Lean.Order Std.WP

namespace Distillery

instance : MonadTail Demonic where
  instCCPO _ := inferInstance
  bind_mono_right h := MonoBind.bind_mono_right h

/-- The collection of a loop that runs until its body breaks. -/
structure FixLoop where

namespace FixLoop

section
variable {m : Type u → Type v} [Monad m] [MonadTail m] {β : Type u}

/-- One iteration of the loop: run the body, continue by `recur` on `yield`, stop on `done`. -/
def step (f : Unit → β → m (ForInStep β)) (recur : β → m β) (b : β) : m β := do
  match ← f () b with
  | .done b' => pure b'
  | .yield b' => recur b'

theorem step_monotone [Nonempty β] (f : Unit → β → m (ForInStep β)) : monotone (step f) :=
  fun _ _ h _ => MonadTail.bind_mono_right fun
    | .done _ => PartialOrder.rel_refl
    | .yield b' => h b'

/-- The loop, as the least fixed point of `step f`. -/
private noncomputable def forIn (_ : FixLoop) (init : β) (f : Unit → β → m (ForInStep β)) : m β :=
  haveI : Nonempty β := ⟨init⟩
  fix (step f) (step_monotone f) init

noncomputable instance : ForIn m FixLoop Unit where
  forIn := FixLoop.forIn

theorem forIn_eq (l : FixLoop) (b : β) (f : Unit → β → m (ForInStep β)) :
    ForIn.forIn l b f = (do
      match ← f () b with
      | .done val => pure val
      | .yield val => ForIn.forIn l val f) := by
  haveI : Nonempty β := ⟨b⟩
  show fix (step f) (step_monotone f) b = _
  rw [fix_eq (step_monotone f)]
  rfl

theorem forIn_induct [Nonempty β] (f : Unit → β → m (ForInStep β)) (motive : (β → m β) → Prop)
    (hadm : admissible motive) (h : ∀ g, motive g → motive (step f g)) :
    motive fun b => ForIn.forIn FixLoop.mk b f :=
  fix_induct (step_monotone f) motive hadm h

end

section
variable {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'} [Monad m] [MonadTail m]
  [CompleteLattice Pred] [CompleteLattice EPosts] [MonadicWP m Pred EPosts]
  [MonadicWP.IsDistrib m]
  {β : Type u}

omit [MonadTail m] in
theorem wp_step_eq (f : Unit → β → m (ForInStep β)) (recur : β → m β) (b : β) (Q : β → Pred)
    (E : EPosts) :
    wp (step f recur b) Q E = wp (f () b) (fun r => match r with
      | .done val => Q val
      | .yield val => wp (recur val) Q E) E := by
  rw [step, MonadicWP.wp_bind_eq]
  congr 1
  funext r
  cases r <;> simp only [MonadicWP.wp_pure_eq]

theorem wp_forIn_eq (l : FixLoop) (b : β) (f : Unit → β → m (ForInStep β)) (Q : β → Pred)
    (E : EPosts) :
    wp (ForIn.forIn l b f) Q E = wp (f () b) (fun r => match r with
      | .done val => Q val
      | .yield val => wp (ForIn.forIn l val f) Q E) E := by
  rw [forIn_eq]
  exact wp_step_eq f (ForIn.forIn l · f) b Q E

end

end FixLoop

section
variable {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'} [Monad m] [MonadTail m]
  [CompleteLattice Pred] [CompleteLattice EPosts] [MonadicWP m Pred EPosts]
  [MonadicWP.IsLaxDistrib m] {β : Type u}

@[spec]
theorem Spec.forIn_fixLoop [∀ P : Pred, PreservesSup (meet P)] {l : FixLoop} {init : β}
    {f : Unit → β → m (ForInStep β)} (measure : Variant β Pred) (inv : WhileInvariant β Pred)
    (einv : EPosts)
    (step : ∀ b (mb : measure.γ),
      ⦃measure.EvalsTo b mb ⊓ inv false b⦄ f () b
      ⦃fun r => match r with
        | .yield b' => measure.EvalsBelow b' mb ⊓ inv false b'
        | .done b' => inv true b'; einv⦄) :
    ⦃inv false init⦄ forIn l init f ⦃fun b => inv true b; einv⦄ := by
  refine Triple.intro <| measure.le_of_total_le init ?_
  refine iSup_le _ _ fun minit => ?_
  suffices key : ∀ (n : measure.γ), Acc measure.rel n → ∀ b,
      ⦃measure.EvalsTo b n ⊓ inv false b⦄ forIn l b f ⦃fun b => inv true b; einv⦄
    from (key minit (measure.wf.apply minit) init).le_wp
  intro n hacc
  induction hacc with
  | intro n _ ih =>
    intro b
    rw [FixLoop.forIn_eq]
    refine Triple.bind (f := fun r => match r with
      | .done val => Pure.pure val
      | .yield val => forIn l val f)
      (f () b) (fun r => match r with
        | .yield b' => measure.EvalsBelow b' n ⊓ inv false b'
        | .done b' => inv true b')
      (step b n) ?_
    rintro (b' | b')
    · exact Triple.pure b' PartialOrder.rel_refl
    · refine Triple.intro ?_
      refine iSup_meet_le fun mb' => ?_
      rw [meet_comm (P := measure.EvalsTo b' mb'), meet_assoc]
      exact CompleteLattice.ofProp_meet_le fun hlt => (ih mb' hlt b').le_wp

@[spec default+10]
theorem Spec.forIn_fixLoop_earlyReturn [∀ P : Pred, PreservesSup (meet P)] {γ δ : Type u}
    {l : FixLoop} {init : β} {f : Unit → Option γ × β → m (ForInStep (Option γ × β))}
    {kRet : Option γ × β → γ → m δ} {k : Option γ × β → m δ} {post : δ → Pred}
    (measure : Variant (Option γ × β) Pred) (inv : WhileInvariant β Pred) (einv : EPosts)
    (step : ∀ b (mb : measure.γ),
      ⦃measure.EvalsTo (none, b) mb ⊓ inv false b⦄ f () (none, b)
      ⦃fun r => match r with
        | .yield (none, b') => measure.EvalsBelow (none, b') mb ⊓ inv false b'
        | .done (none, b') => inv true b'
        | .done (some x, b') => wp (kRet (some x, b') x) post einv
        | .yield (some _, _) => ⊥; einv⦄)
    (exit : ∀ b, ⦃inv true b⦄ k (none, b) ⦃post; einv⦄) :
    ⦃inv false init⦄
    (forIn l (none, init) f >>= fun s =>
      Break.runK.match_1 (fun _ => m δ) s.fst (fun x => kRet s x) (fun _ => k s))
    ⦃post; einv⦄ := by
  let inv' : WhileInvariant (Option γ × β) Pred := WhileInvariant.mk fun exit s =>
    match s.1, exit with
    | none, _ => inv exit s.2
    | some x, true => wp (kRet s x) post einv
    | some _, false => ⊥
  refine Triple.bind_earlyReturn (mid := fun s => inv' true s)
    (Spec.forIn_fixLoop measure inv' einv ?_) (fun _ _ => PartialOrder.rel_refl) exit
  rintro ⟨_ | x, b⟩ mb
  · refine ⟨Triple.entails_wp_of_post (step b mb) ?_⟩
    rintro (⟨_ | x, b'⟩ | ⟨_ | x, b'⟩) <;> first | exact PartialOrder.rel_refl | exact bot_le _
  · exact ⟨PartialOrder.rel_trans (meet_le_right _ _) (bot_le _)⟩

end


/-- `repeat'` is `repeat` over `FixLoop`. -/
syntax "repeat' " doSeq : doElem
/-- `while'` is `while` over `FixLoop`. -/
syntax "while' " termBeforeDo " do " doSeq : doElem

macro_rules
  | `(doElem| repeat' $seq) => `(doElem| for _ in FixLoop.mk do $seq)
macro_rules
  | `(doElem| while' $c do $seq) => `(doElem| repeat' if $c then $seq else break)

end Distillery
