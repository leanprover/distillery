import Demo.Regs

/-!
# The state as values

The last layer of a chain relates a program in `StateT σ Demonic` to a program in `Demonic` under
`Concretization.dropState`: the abstract program has no state, and its values carry the state of
the concrete program. The return relation `fun _ av t => t ≐ av` relates the final state `t` to the
returned value `av`.

`wrp_modify_bind_dropState` turns `modify f >>= k` at the state `t` into
`have o := f t; set o >>= k`. The value solver abstracts `f t` to an abstract value `w`, and the
abstract program binds it by `have o := w`. `wrp_set_bind_dropState` continues with `k ()` on the
state `o`, with no abstract step.

`wrp_forIn_bind_dropState` relates a loop to a loop whose value is a tuple. The invariant
`R c t a` relates the concrete loop value `c` and the state `t` to the abstract loop value `a`, which
holds both, and `D c t a` does the same when the loop stops. The concrete body and the concrete
continuation start with `have i := readVar c; have o := readVar t`. `readVar` is the identity,
and `distill` binds `readVar c` by a `have` of its abstract value. For the invariant
`c ≐ a.1 ∧ t ≐ a.2`, the abstract body and the abstract continuation thus start with
`have i := a.1; have o := a.2`. With `wrp_modify_bind_dropState`, the abstract loop is the `do`
encoding of the two mutable variables `i` and `o`, and it prints as a loop with two `let mut`.

The value rules `abs_getElem!`, `abs_addNat`, `abs_subNat`, `abs_divNat`, `abs_set!`,
`abs_blt`, `abs_leNat`, `abs_toInt`, `abs_ltInt`, `abs_leInt` and `abs_some`
abstract the array reads, the index arithmetic, the comparisons and the array updates of the array
programs. `abs_unit` abstracts the state `()` of a program that only reads.
-/

open Std.WP Lean.Order Distillery

namespace Distillery.Kraken

@[distill_pure] distill_congr abs_getElem! getElem!
@[distill_pure] distill_congr abs_addNat (· + · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_subNat (· - · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_set! Array.set!
@[distill_pure] distill_congr abs_blt Nat.blt
@[distill_pure] distill_congr abs_leNat (· ≤ · : Nat → Nat → Prop)
@[distill_pure] distill_congr abs_divNat (· / · : Nat → Nat → Nat)
@[distill_pure] distill_congr abs_toInt (BitVec.toInt · : BitVec 64 → Int)
@[distill_pure] distill_congr abs_ltInt (· < · : Int → Int → Prop)
@[distill_pure] distill_congr abs_leInt (· ≤ · : Int → Int → Prop)
@[distill_pure] distill_congr abs_some (Option.some · : Nat → Option Nat)

@[distill_pure] theorem abs_unit (c : PUnit) : PureRefinement c PUnit.unit True Eq := fun _ => rfl

def readVar {α : Type} (x : α) : α := x

@[distill_pure] theorem abs_readVar {α β : Type} {c : α} {x : β} {P : Prop} {R : α → β → Prop}
    (h : PureRefinement c x P R) : PureRefinement (readVar c) x P R := h

section
variable {σ : Type} {E : EStack⟨⟩}

theorem wp_set {α : Type} (s : σ) (k : PUnit → StateT σ Demonic α) (Q : α → σ → Prop) (t : σ) :
    wp (set s >>= k) Q E t = wp (k ()) Q E s := by
  rw [MonadicWP.wp_bind_eq]
  simp only [StateT.wp_apply_eq, set, MonadStateOf.set, StateT.set, StateT.run, MonadicWP.wp_pure_eq]

@[distill high] theorem wrp_set_bind_dropState {CV AV : Type} {s : σ}
    {k : PUnit → StateT σ Demonic CV} {a : Demonic AV} {Q : CV → AV → σ → Prop} :
    (fun _ => wrp Concretization.dropState (k ()) a Q E s)
      ⊑ wrp Concretization.dropState (set s >>= k) a Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] at ht
  obtain ⟨hk, hw⟩ := ht
  rw [wp_set]
  exact wrp_transport (P := wrp Concretization.dropState (k ()) a Q E) PartialOrder.rel_refl Qa Ea
    s (by simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred]; exact ⟨hk, hw⟩)

@[distill high] theorem wrp_modify_bind_dropState {CV AV : Type} {f : σ → σ}
    {k : PUnit → StateT σ Demonic CV} {a : Demonic AV} {Q : CV → AV → σ → Prop} :
    (fun t => wrp Concretization.dropState (have o := f t; set o >>= k) a Q E t)
      ⊑ wrp Concretization.dropState (modify f >>= k) a Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] at ht
  obtain ⟨hk, hw⟩ := ht
  have h := wrp_transport (P := wrp Concretization.dropState (set (f t) >>= k) a Q E)
    PartialOrder.rel_refl Qa Ea t
    (by simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred]; exact ⟨hk, hw⟩)
  rw [wp_set] at h
  rw [MonadicWP.wp_bind_eq, St.wp_modify]
  exact h

theorem wrp_readVar_dropState {CV AV : Type} {x : StateT σ Demonic CV} {a : Demonic AV}
    {Q : CV → AV → σ → Prop} :
    (fun t => wrp Concretization.dropState (have o := readVar t; set o >>= fun _ => x) a Q E t)
      ⊑ wrp Concretization.dropState x a Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro t ht
  simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred] at ht
  obtain ⟨hk, hw⟩ := ht
  have h := wrp_transport (P := wrp Concretization.dropState (set t >>= fun _ => x) a Q E)
    PartialOrder.rel_refl Qa Ea t
    (by simp only [meet_apply, meet_prop_eq_and, Concretization.dropState_pred]; exact ⟨hk, hw⟩)
  rwa [wp_set] at h

theorem wrp_forIn_bind_dropState {βc βa γc γa : Type} (R D : LockstepInvariant βc σ βa) (cinit : βc)
    (ainit : βa) {fc : Unit → βc → StateT σ Demonic (ForInStep βc)}
    {fa : βa → Demonic (ForInStep βa)} {kc : βc → StateT σ Demonic γc} {ka : βa → Demonic γa}
    {Q : γc → γa → σ → Prop}
    (hbody : ∀ c a, (fun t => R c t a) ⊑ fun t => wrp Concretization.dropState
      (have i := readVar c; have o := readVar t; set o >>= fun _ => fc () i) (fa a)
      (fun rc ra t => match rc with
        | .yield c' => ∃ a', R c' t a' ∧ ra = .yield a'
        | .done c' => ∃ a', D c' t a' ∧ ra = .done a') E t)
    (hk : ∀ c a, (fun t => D c t a) ⊑ fun t => wrp Concretization.dropState
      (have i := readVar c; have o := readVar t; set o >>= fun _ => kc i) (ka a) Q E t) :
    (fun t => R cinit t ainit) ⊑ wrp Concretization.dropState
      (forIn FixLoop.mk cinit fc >>= kc) ((forIn FixLoop.mk ainit fun _ p => fa p) >>= ka) Q E := by
  haveI : Nonempty βa := ⟨ainit⟩
  refine PartialOrder.rel_trans ?_ RefSpec.bind.le_wrp
  refine PartialOrder.rel_trans (RefSpec.forIn_fixLoop_lockstep (fa := fun _ a => fa a)
    (fun _ X t h => by simpa only [Concretization.dropState_pred, iSup_apply] using h)
    (fun c a t => R c t a)
    (Q := fun c a t => D c t a) fun c a => ⟨PartialOrder.rel_trans (hbody c a)
      (PartialOrder.rel_trans wrp_readVar_dropState (wrp_mono_post fun rc ra t h => ?_))⟩).le_wrp
    (wrp_mono_post fun c a => PartialOrder.rel_trans (hk c a) wrp_readVar_dropState)
  have h := (stepRel_iff R (fun c a t => D c t a) rc ra t).mp h
  cases rc <;> cases ra <;> first | exact h | exact h.elim

end

end Distillery.Kraken
