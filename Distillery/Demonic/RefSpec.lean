module

public import Distillery.Refinement.Basic
public import Distillery.Demonic.WP

/-!
# The refinement specs of `Demonic`

`Refinement.pure_rel` lifts `PureRefinement` to programs: the abstract program of `pure cv` is
`do Demonic.assert P; pure av`, and the continuation receives `cv` as a variable `c` together with the
hypothesis `PureRefinement c x True Q`.
-/

public section

open Std.WP Lean.Order Distillery Distillery.Concretization

namespace Distillery

theorem Refinement.pure_rel {CM : Type → Type} [Monad CM] [MonadicWP CM Prop EStack⟨⟩]
    [MonadicWP.IsLaxDistrib CM]
    {CV AV : Type} {cv : CV} {av : AV} {P : Prop} {R : CV → AV → Prop}
    (h : PureRefinement cv av P R) {Q : CV → AV → Prop} {E : EStack⟨⟩} :
    ⦃(∀ c x, c = cv → PureRefinement c x True R → Q c x)⦄ (Pure.pure cv : CM CV)
      ⪯[Concretization.id] (Demonic.assert P >>= fun _ => Pure.pure av) ⦃Q; E⦄ := by
  by_cases hP : P
  · rw [Demonic.assert_bind_of_pos hP]
    exact ⟨PartialOrder.rel_trans (fun hpre => hpre cv av rfl (PureRefinement.of_rel (h hP)))
      (wrp_pure cv av)⟩
  · rw [Demonic.assert_bind_of_neg hP]
    exact Refinement.fail rfl fun _ _ => Demonic.wp_fail_eq _ _

end Distillery
