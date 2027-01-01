import Distillery.Demonic.StateT
import Distillery.RefSpec.State
import Distillery.RefSpec.Loop

/-!
# A loop without a spec in tail position under an exit layer

The loop `repeat` of core runs over `Loop`, which has no specs. In `loop`, it is the last statement of a
program with an exit layer.

The bug: a spec rewrote the loop `l` to `l >>= pure`, no spec of a loop applied, and the spec of `bind`
returned to the goal for `l`. The run did not end.
-/

open Std.WP Lean.Order Distillery
open Distillery.Concretization (ofStateRepr)
namespace Distillery.ExitTailLoop
attribute [local distill_pure low] PureRefinement.refl

noncomputable def loop : ExceptT Nat (StateT (Nat × Nat) Demonic) Unit := do
  repeat
    set (0, 0)

/--
error: No spec applicable to program forIn { } PUnit.unit fun x __s => do
  set (0, 0)
  pure
      (ForInStep.yield
        PUnit.unit) in monad ExceptT Nat
  (StateT (Nat × Nat)
    Demonic). Candidates were [SpecProof.global Distillery.RefSpec.forIn_pure_exit_tail,
 SpecProof.global Distillery.RefSpec.forIn_pure].
-/
#guard_msgs in
distill_def loopA : StateT Nat Demonic Unit from
  ⦃fun _ => True⦄ loop ⪯[ofStateRepr Prod.fst] loopA
    ⦃fun _ _ _ => True; (fun _ _ _ => True, estack⟨⟩)⦄
  using [loop]

end Distillery.ExitTailLoop
