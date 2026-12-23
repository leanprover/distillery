module

public import Lean.Elab.Tactic.VCGen.SimpAttr
public import Lean.Elab.Tactic.VCGen.RIntroAttr

/-!
# The rule sets of `distill`

- `@[distill_simp]`: the `Sym.simp` theorems that `distill` rewrites values, hypotheses, state
  arguments and verification conditions with.
- `@[distill_rintro]`: the rules by which `distill` destructures a binder while it introduces the
  binders of a target, in the format of `@[vcgen_rintro]`.

`Distillery.Tactic.Distill.SetsInit` adds the theorems of `@[vcgen_simp]` to `@[distill_simp]`, and
the rules of `@[vcgen_rintro]` to `@[distill_rintro]`.
-/

public section

open Lean Meta Elab.Tactic.VCGen

namespace Distillery.Tactic.Distill

initialize distillSimpExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `distill_simp
    "a `Sym.simp` theorem that `distill` rewrites values, hypotheses and verification conditions with"

initialize distillRIntroExt : SimpleScopedEnvExtension RIntroEntry (DiscrTree RIntroEntry) ←
  registerSimpleScopedEnvExtension {
    initial := .empty
    addEntry := fun d e => d.insertKeyValue e.keys e }

initialize registerBuiltinAttribute {
  name := `distill_rintro
  descr := "a rule by which `distill` destructures a binder while introducing binders"
  add := fun declName stx kind => do
    let prio ← getAttrParamOptPrio stx[1]
    let e ← (mkRIntroEntry declName prio).run'
    distillRIntroExt.add e kind
}

/-- The rules of `@[distill_rintro]`. -/
def getDistillRIntros : MetaM (DiscrTree RIntroEntry) :=
  return distillRIntroExt.getState (← getEnv)

end Distillery.Tactic.Distill
