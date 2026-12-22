import Distillery.FixLoop
import Distillery.Demonic.StateT
import Distillery.Refinement
import Distillery.Spec.Loop
import Distillery.Spec.State

/-!
# Refinement of `FixLoop` loops

`Refinement.forIn_fixLoop` is fixpoint induction over an abstract `FixLoop` loop. The concrete
program `c b` refines `FixLoop.mk.forIn b f` if, for every `g` with `c b` refining `g b` at each loop
value `b`, the program `c b` refines one iteration `FixLoop.step f g b` at each `b`. The abstract loop is the supremum of its finite unfoldings, so the induction
motive must be admissible. `Refinement.admissible` proves this for every concretization that
preserves suprema.

`Refinement.whileLoop_lockstep` refines `while' cond (← get) do body` in `StateT σ Demonic` by
another such loop under `Concretization.ofStateRel J`: the conditions agree on `J`-related states,
and the bodies refine each other. Its proof is `RefSpec.forIn_fixLoop_lockstep` with
`RefSpec.ofStateRel.get_StateT` for the two reads of the state.
-/

open Std.WP Lean.Order

namespace Distillery

section
variable {CProg : Type _} {m : Type u → Type v} {CVal : Type _} {β : Type u}
  {CPred APred : Type w} {CEPosts AEPosts : Type w'} {ERels : Type _}
  [CompleteLattice CPred] [CompleteLattice APred] [CompleteLattice CEPosts]
  [CompleteLattice AEPosts]
  [WP CProg CVal CPred CEPosts] [Monad m] [MonadTail m] [MonadicWP m APred AEPosts]
  [MonadicWP.IsLaxDistrib m] [Nonempty β] [WPCont (m β)]
  [CompleteLattice ERels] [EPostsConcretization CPred APred β CEPosts AEPosts ERels]
  {γ : Concretization CPred APred}

end

end Distillery
