import DistilleryTests.Setup.Blocks

/-!
# A local refinement hypothesis is a spec

Core `vcgen` takes every local hypothesis `⦃P⦄ x ⦃Q; E⦄` or `pre ⊑ wp …` as a spec at the priority
`low`, also when the list of the run has no `*`. `distill` follows core's local specs: a local
hypothesis `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` or `pre ⊑ wrp γ c a Q E` is a spec of the `wrp` goals.
`Scope.collectLocalSpecs` of `Distillery/Tactic/Distill/Shim.lean` collects these specs at the
place and in the order of core's `Scope.collectLocalSpecs`.

In `refinementHyp`, the hypothesis `h` refines the opaque program `body` to `bodyA`, and the spec
`h` assigns the hole `refinementHyp := bodyA`. In `wrpHyp`, the hypothesis `h` states the same fact
in the form `pre ⊑ wrp …`.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.LocalSpec

noncomputable opaque body : BlockM CS Unit
noncomputable opaque bodyA : BlockM (BitVec 64) Unit

distill_def refinementHyp
    (h : ∀ (Q : Unit → Unit → CS → Prop) (E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩),
      ⦃fun _ => True⦄ body ⪯[ofStateRepr view] bodyA ⦃Q; E⦄) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ body ⪯[ofStateRepr view] refinementHyp
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄

example : refinementHyp = bodyA := rfl

distill_def wrpHyp
    (h : ∀ (Q : Unit → Unit → CS → Prop) (E : (Lbl → Lbl → CS → Prop) × EStack⟨⟩),
      (fun _ => True) ⊑ wrp (ofStateRepr view) body bodyA Q E) : BlockM (BitVec 64) Unit from
  ⦃fun _ => True⦄ body ⪯[ofStateRepr view] wrpHyp
    ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄

example : wrpHyp = bodyA := rfl

end Distillery.Blocks.LocalSpec
