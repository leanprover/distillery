import Lean.Meta.Sym.Simp.Attr

/-!
# The `Sym.simp` sets of the demo's `sym_simp_synth` steps

`@[kraken_sym_simp]` collects the rules that the `sym_simp_synth` steps of the demo rewrite with
after visiting the subterms of a term: the monad laws, the unfolding of the block loop, and the
lemmas of the machine state. `@[kraken_sym_simp_pre]` collects the rules that rewrite before:
the laws that push a handler of `tryCatch` into its body. `Demo.SymSimpSetInit` seeds the two sets
and registers the `Sym.simp` variant `kraken` of the steps.
-/

namespace Distillery.Kraken

initialize krakenSymSimpExt : Lean.Meta.Sym.Simp.SymSimpExtension ←
  Lean.Meta.Sym.Simp.registerSymSimpAttr `kraken_sym_simp
    "a `Sym.simp` theorem of the `sym_simp_synth` steps of the demo"

initialize krakenSymSimpPreExt : Lean.Meta.Sym.Simp.SymSimpExtension ←
  Lean.Meta.Sym.Simp.registerSymSimpAttr `kraken_sym_simp_pre
    "a `Sym.simp` theorem that the `sym_simp_synth` steps of the demo rewrite with before visiting
    the subterms of a term"

end Distillery.Kraken
