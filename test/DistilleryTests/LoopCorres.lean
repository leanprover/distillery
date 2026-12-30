import Distillery.Demonic
import Distillery.RefSpec.State
import Distillery.Tactic.Distill.Congr

/-!
# Loop refinement in lockstep

`distill` abstracts a loop over a counter value with `RefSpec.forIn_fixLoop`. The
invariant relates the two loop values by `Eq`, and the synthesized loop has the body of the
concrete loop. The last example gives the abstract loop.
-/

open Std.WP Lean.Order Distillery

namespace DistilleryTests.LoopCorres

attribute [local distill_pure low] PureRefinement.refl
@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)
@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

noncomputable def count (n : Nat) : StateT Nat Demonic Nat :=
  forIn FixLoop.mk 0 fun _ i => if i < n then pure (.yield (i + 1)) else pure (.done i)

distill_def countA (n : Nat) : StateT Nat Demonic Nat from
  ⦃(⊤ : Nat → Prop)⦄ (count n) ⪯[Concretization.ofStateRepr (id : Nat → Nat)] countA
    ⦃fun bc ba _ => PureRefinement bc ba True Eq⦄
  using [count]
  invariants
  · fun _ c a _ => PureRefinement c a True Eq

/--
info: def DistilleryTests.LoopCorres.countA : Nat → StateT Nat Demonic Nat :=
fun n => forIn { } 0 fun a ba => if ba < n then pure (ForInStep.yield (ba + 1)) else pure (ForInStep.done ba)
-/
#guard_msgs in
#print countA

example (n : Nat) : ⦃(⊤ : Nat → Prop)⦄ (count n) ⪯[Concretization.ofStateRepr (id : Nat → Nat)]
    (forIn FixLoop.mk 0 fun _ i => if i < n then pure (.yield (i + 1)) else pure (.done i) :
      StateT Nat Demonic Nat)
    ⦃fun bc ba _ => bc = ba⦄ := by
  distill [count]
    invariants
    · fun _ c a _ => PureRefinement c a True Eq

end DistilleryTests.LoopCorres
