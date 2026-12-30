import Distillery.Refinement
import Demo.Kraken.WP

open Std.WP Lean.Order Distillery
open scoped Program.WP

namespace Distillery.Kraken

variable [Host] [FunDecls]
  {AM : Type → Type} [Monad AM] {APred : Type} {AEPosts : Type} {ERels ERels' : Type}
  [CompleteLattice APred] [CompleteLattice AEPosts]
  [MonadicWP AM APred AEPosts] [MonadicWP.IsDistrib AM]
  [CompleteLattice ERels] [CompleteLattice ERels']
  {γ : Concretization (MachineData → Prop) APred}

@[distill] theorem RefSpec.cons {AV AV₂ : Type}
    [EPostsConcretization (MachineData → Prop) APred AV (Int64 → MachineData → Prop) AEPosts ERels]
    [EPostsConcretization (MachineData → Prop) APred AV₂ (Int64 → MachineData → Prop) AEPosts ERels']
    {opE : ERels' → ERels} [EPostsConcretization.OnBind (MachineData → Prop) APred AV AV₂
      (Int64 → MachineData → Prop) AEPosts opE]
    (d : Directive) (p : Program) (a : AM AV) (k : AV → AM AV₂)
    {Q : Unit → AV₂ → MachineData → Prop} {E : ERels'}
    (hN : Program.labels (d :: p) = []) :
    ⦃wrp γ d a (fun _ x => wrp γ p (k x) Q E) (opE E)⦄ (d :: p) ⪯[γ] (a >>= k) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  refine PartialOrder.rel_trans (le_meet _ _ _ (meet_le_left _ _)
    (PartialOrder.rel_trans (meet_le_right _ _)
      (γ.pred_mono (PartialOrder.rel_of_eq (MonadicWP.wp_bind_eq a k Qa Ea))))) ?_
  refine PartialOrder.rel_trans
    (meet_le_of_le_himp
      (PartialOrder.rel_trans (iInf_le _ (fun av => wp (k av) Qa Ea)) (iInf_le _ Ea))) ?_
  refine PartialOrder.rel_trans
    (WP.wp_mono_epost (x := d) (EPostsConcretization.OnBind.ePosts_le γ E _ Qa Ea)) ?_
  refine PartialOrder.rel_trans
    (WP.wp_mono_post (x := d)
      (post' := fun _ => wp p (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea)) ?_) ?_
  · intro _
    show iSup (fun av => wrp γ p (k av) Q E ⊓ γ.pred (wp (k av) Qa Ea)) ⊑ _
    refine iSup_le _ _ fun av => ?_
    exact meet_le_of_le_himp
      (PartialOrder.rel_trans (iInf_le _ Qa) (iInf_le _ Ea))
  · intro s hw
    exact Program.wp_cons hN hw

@[distill] theorem RefSpec.nil
    [EPostsConcretization (MachineData → Prop) APred Unit (Int64 → MachineData → Prop) AEPosts ERels]
    {Q : Unit → Unit → MachineData → Prop} {E : ERels} :
    ⦃Q () ()⦄ ([] : Program) ⪯[γ] (pure () : AM Unit) ⦃Q; E⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, MonadicWP.wp_pure_eq] at hs
  obtain ⟨hQ, hQa⟩ := hs
  refine Triple.le_wp Program.WP.Spec.nil s ?_
  show γ.post Q Qa () s
  simp only [Concretization.post_pi]
  exact ⟨(), hQ, hQa⟩

end Distillery.Kraken
