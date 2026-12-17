import Distillery.Demonic.StateT
import Distillery.Refinement

/-!
# Leaving a function through an exception

A block program `b` leaves a function through the exception `e`. `catchExit e b` is the function:
it returns where `b` throws `e`, and throws every other label again. The layers of a refinement
chain relate such caught programs, and their structuring passes remove the catch by equations.

`transport_catchExit` connects the chain to the concrete program at the top: a triple
about `catchExit e b` and a refinement of the concrete program to `b` give a triple about the
concrete program, whose exception postcondition at `e` is the return postcondition of the caught
program.

The last layer of a chain relates a block program `c` to a pure value under `Concretization.dropState`.
`wrp_dropState_throw` applies when `c` leaves through the exception `l` with the final state `v`: `c`
refines `pure v`. `wrp_dropState_ret` applies when `c` returns the value `r`: `c` refines `pure r`.
-/

open Std.WP Lean.Order

namespace Distillery.Kraken

section
variable {κ σ : Type} [DecidableEq κ]

def catchExit (e : κ) (b : ExceptT κ (StateT σ Demonic) Unit) : ExceptT κ (StateT σ Demonic) Unit :=
  tryCatch b (fun l => if l = e then pure () else throw l)

theorem wp_catchExit (e : κ) (b : ExceptT κ (StateT σ Demonic) Unit) (Q : Unit → σ → Prop)
    (E : (κ → σ → Prop) × EStack⟨⟩) (s : σ) :
    wp (catchExit e b) Q E s = wp b Q (fun l t => if l = e then Q () t else E.1 l t, E.2) s := by
  have h : (fun l => wp (if l = e then pure () else throw l : ExceptT κ (StateT σ Demonic) Unit) Q E)
      = fun l t => if l = e then Q () t else E.1 l t := by
    funext l t
    by_cases hl : l = e
    · simp [hl, MonadicWP.wp_pure_eq]
    · simp [hl, ExceptT.wp_throw]
  rw [catchExit, ExceptT.wp_tryCatch, h]

end

section
variable {κ σ : Type} [DecidableEq κ] {CProg CVal CPred CEPosts : Type _} {ERels : Type _}
  [CompleteLattice CPred] [CompleteLattice CEPosts] [WP CProg CVal CPred CEPosts]
  [CompleteLattice ERels]
  [EPostsConcretization CPred (σ → Prop) CEPosts ((κ → σ → Prop) × EStack⟨⟩) ERels]
  [Heyting CPred]

theorem transport_catchExit {e : κ} {γ : Concretization CPred (σ → Prop)}
    {P : CPred} {Q : CVal → Unit → CPred} {E : ERels} {c : CProg} {b : ExceptT κ (StateT σ Demonic) Unit}
    {Pb : σ → Prop} {Qb : Unit → σ → Prop} {Eb : (κ → σ → Prop) × EStack⟨⟩}
    (h : ⦃P⦄ c ⪯[γ] b ⦃Q; E⦄) (hb : Triple (catchExit e b) Pb Qb Eb) :
    Triple c (P ⊓ γ.pred Pb) (γ.post Q Qb)
      (EPostsConcretization.ePosts γ E
        ((fun l t => if l = e then Qb () t else Eb.1 l t, Eb.2) : (κ → σ → Prop) × EStack⟨⟩)) :=
  h.transport ⟨fun s hs => (wp_catchExit e b Qb Eb s).mp (hb.le_wp s hs)⟩

end

theorem wrp_dropState_throw {CProg σ ε CV : Type}
    [WP CProg CV (σ → Prop) ((ε → σ → Prop) × EStack⟨⟩)] {c : CProg} {P : σ → Prop} {v : σ}
    {l : ε} {Q : CV → σ → σ → Prop} {E : (ε → σ → Prop) × EStack⟨⟩}
    (h : Triple c P (fun _ _ => False) (fun l' o => l' = l ∧ o = v, estack⟨⟩)) :
    (fun o => P o ∧ E.1 l v) ⊑ wrp (Concretization.dropState) c (Pure.pure v : Id σ) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro o ho
  simp only [meet_apply, meet_prop_eq_and] at ho
  obtain ⟨⟨hP, hE⟩, -⟩ := ho
  refine WP.wp_mono (x := c) ?_ ?_ o (h.le_wp o hP)
  · intro _ _ hq
    exact hq.elim
  · refine Prod.mk_le _ _ _ ?_ PartialOrder.rel_refl
    rintro l' o' ⟨rfl, rfl⟩
    exact hE

theorem wrp_dropState_ret {CProg σ ε α : Type}
    [WP CProg α (σ → Prop) ((ε → σ → Prop) × EStack⟨⟩)] {c : CProg} {P : σ → Prop}
    {r : α} {Q : α → α → σ → Prop} {E : (ε → σ → Prop) × EStack⟨⟩}
    (h : Triple c P (fun v _ => v = r) (fun _ _ => False, estack⟨⟩)) :
    (fun o => P o ∧ ∀ o', Q r r o') ⊑ wrp (Concretization.dropState) c (Pure.pure r : Id α) Q E := by
  refine wrp_intro fun Qa Ea => ?_
  intro o ho
  simp only [meet_apply, meet_prop_eq_and] at ho
  obtain ⟨⟨hP, hQ⟩, hw⟩ := ho
  refine WP.wp_mono (x := c) ?_ ?_ o (h.le_wp o hP)
  · intro v o' hv
    rw [Concretization.post_pi]
    exact ⟨r, hv ▸ hQ o', hw⟩
  · refine Prod.mk_le _ _ _ ?_ PartialOrder.rel_refl
    intro _ _ hf
    exact hf.elim

end Distillery.Kraken
