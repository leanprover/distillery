import Lean.Meta.Sym.Simp.Attr

/-!
# The `Sym.simp` set of block-loop structuring

`@[block_loop_sym_simp]` collects the laws that push a handler of `tryCatch` into its body: the laws
of `throw`, `pure` and nested `tryCatch`, and the laws by which a handler crosses a `condState` and a
loop that never throws the label of the handler. A `Sym.simp` variant of a structuring step rewrites
with this set before it visits the subterms of a term, as in
`pre := beta >> proj >> reduce_control >> rewrite block_loop_sym_simp with self`.
-/

namespace Distillery.Kraken

initialize blockLoopSymSimpExt : Lean.Meta.Sym.Simp.SymSimpExtension ←
  Lean.Meta.Sym.Simp.registerSymSimpAttr `block_loop_sym_simp
    "a `Sym.simp` theorem that pushes a handler of `tryCatch` into its body"

end Distillery.Kraken
