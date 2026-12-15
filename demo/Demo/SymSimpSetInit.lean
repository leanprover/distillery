import Demo.SymSimpSet
import Distillery.BlockLoop
import Distillery.Tactic.VCGen.SymSimpVariant
import Demo.SymSimpDischarger
import Std.Internal.Order.Automation

/-!
# The seed of the demo's `Sym.simp` sets, and the variant `kraken`

`@[kraken_sym_simp]` starts with the theorems of core's `@[sym_simp]` and `@[vcgen_simp]`, the
logic and lattice laws, and with the monad laws that every `sym_simp_def` step of the demo uses.
This module imports only core and Distillery, so the two sets of core hold core's theorems here.
`@[kraken_sym_simp_pre]` starts with the `tryCatch` laws of the block loop.

Every `sym_simp_def` step of the demo simplifies with the variant `kraken`. Before visiting the
subterms of a term, `kraken` reduces beta-redexes, projections, matches and conditions, and rewrites
with `@[kraken_sym_simp_pre]`. After, it evaluates ground terms, reduces equations of constructors
and rewrites with `@[kraken_sym_simp]`. The variant reads the two sets at each step, so a theorem
tagged after this module takes part in the later steps.
-/

namespace Distillery.Kraken

run_meta do
  for thms in [← Lean.Meta.Sym.Simp.getSymSimpTheorems,
      ← Lean.Elab.Tactic.VCGen.vcgenSimpExt.getTheorems] do
    for thm in thms.thms.values ++ thms.fallback.values do
      krakenSymSimpExt.add thm

attribute [kraken_sym_simp] pure_bind bind_pure bind_pure_unit true_and eq_self_iff_true
  BitVec.setWidth_eq

attribute [kraken_sym_simp_pre] BlockLoop.tryCatch_pure BlockLoop.tryCatch_throw
  BlockLoop.tryCatch_tryCatch tryCatch_condState tryCatch_forIn_bind tryCatch_map_forIn
  tryCatch_forIn tryCatch_forIn_bind_header tryCatch_map_forIn_header tryCatch_forIn_header

register_sym_simp kraken where
  pre := beta >> proj >> reduce_control >> rewrite kraken_sym_simp_pre with self_or_grind
  post := ground >> ctor_eq >> rewrite kraken_sym_simp with self_or_grind
  discharger := self_or_grind
  maxDischargeDepth := 64

end Distillery.Kraken
