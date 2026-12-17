import Demo.SymSimpSet
import Demo.BlockLoop
import Distillery.Tactic.Distill.SymSimpVariant
import Demo.SymSimpDischarger
import Std.Internal.Order.Automation

/-!
# The seed of the demo's `Sym.simp` sets, and the variant `kraken`

`@[kraken_sym_simp]` starts with the theorems of core's `@[sym_simp]` and `@[vcgen_simp]`, the
logic and lattice laws, and with the monad laws that every `sym_simp_synth` step of the demo uses.
This module imports only core and Distillery, so the two sets of core hold core's theorems here.
`@[kraken_sym_simp_pre]` starts with the theorems of `@[block_loop_sym_simp]`.

Every `sym_simp_synth` step of the demo simplifies with the variant `kraken`. Before visiting the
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

run_meta do
  let thms ← blockLoopSymSimpExt.getTheorems
  for thm in thms.thms.values ++ thms.fallback.values do
    krakenSymSimpPreExt.add thm

register_sym_simp kraken where
  pre := beta >> proj >> reduce_control >> rewrite kraken_sym_simp_pre with self_or_grind
  post := ground >> ctor_eq >> rewrite kraken_sym_simp with self_or_grind
  discharger := self_or_grind
  maxDischargeDepth := 64

end Distillery.Kraken
