import Lean.Meta.Sym.Simp.Attr

/-!
# The `Sym.simp` set of the demo's `sym_simp_def` steps

`@[kraken_sym_simp]` collects the rules that the `sym_simp_def` steps of the demo rewrite with:
the monad laws, the unfolding of the block loop, and the lemmas of the machine state.
`Demo.SymSimpSetInit` seeds it with core's `@[sym_simp]` and the laws of core and Distillery.
-/

namespace Distillery.Kraken

initialize krakenSymSimpExt : Lean.Meta.Sym.Simp.SymSimpExtension ←
  Lean.Meta.Sym.Simp.registerSymSimpAttr `kraken_sym_simp
    "a `Sym.simp` theorem of the `sym_simp_def` steps of the demo"

end Distillery.Kraken
