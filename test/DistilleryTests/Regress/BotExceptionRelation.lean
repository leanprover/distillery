import Distillery.Demonic.StateT
import Distillery.PureRefinement
import Distillery.Tactic.VCGen.Command

/-!
# A spec with the exception relation `⊥`

The spec `flipp_true` is a `Refinement` in `StateT Bool Demonic` without an exception relation, so
its exception relation is `⊥`. The rule built from `flipp_true` weakens `⊥` to the relation of the
goal by `wrp_mono_bot_le`, applied to the prefix of the goal. The kernel checks the instance
arguments of `wrp_mono_bot_le` against that prefix.

The test pins the deviation "rule construction for `wrp` specs" of `docs/vcgen-fork.md`.
-/

open Std.WP Lean.Order Distillery

namespace BotExceptionRelationTest

abbrev SM := StateT Bool Demonic

def flipp (_ : Bool) : SM Unit := modify not

theorem wp_flipp (b : Bool) (Q : Unit → Bool → Prop) (E : EStack⟨⟩) (s : Bool) :
    wp (flipp b) Q E s = Q () (!s) := rfl

@[distill] theorem flipp_true :
    ⦃fun s => s = true⦄ (flipp true) ⪯[Concretization.id (Bool → Prop)] (flipp true)
      ⦃fun _ _ s => s = false⦄ := by
  refine ⟨wrp_intro fun Qa Ea => ?_⟩
  intro s h
  simp only [meet_apply, meet_prop_eq_and, Concretization.id_pred, wp_flipp] at h ⊢
  rw [Concretization.post_pi]
  exact ⟨(), by rw [h.1]; rfl, h.2⟩

synth_def flipA : SM Unit from
  ⦃fun s => s = true⦄ (flipp true) ⪯[Concretization.id (Bool → Prop)] flipA ⦃fun _ _ _ => True⦄
  by distill [] with finish

example : flipA = flipp true := rfl

end BotExceptionRelationTest
