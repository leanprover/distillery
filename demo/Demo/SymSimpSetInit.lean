import Demo.SymSimpSet
import Distillery.BlockLoop
import Std.Internal.Order.Automation

/-!
# The seed of `@[kraken_sym_simp]`

The set starts with the theorems of core's `@[sym_simp]` and `@[vcgen_simp]`, the logic and
lattice laws, and with the monad laws that every `sym_simp_def` step of the demo uses. This module imports only core and Distillery, so the two sets
hold core's theorems here.
-/

namespace Distillery.Kraken

run_meta do
  for thms in [← Lean.Meta.Sym.Simp.getSymSimpTheorems,
      ← Lean.Elab.Tactic.VCGen.vcgenSimpExt.getTheorems] do
    for thm in thms.thms.values ++ thms.fallback.values do
      krakenSymSimpExt.add thm

attribute [kraken_sym_simp] pure_bind bind_pure bind_pure_unit true_and eq_self_iff_true
  BitVec.setWidth_eq

end Distillery.Kraken
