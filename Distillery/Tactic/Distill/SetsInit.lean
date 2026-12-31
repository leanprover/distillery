module

public import Distillery.Tactic.Distill.Sets
public meta import Distillery.Tactic.Distill.Sets
public meta import Std.Internal.Order.Automation
public meta import Std.WP.Automation

/-!
# The theorems of `vcgen` in the rule sets of `distill`

This module imports only core and `Distillery.Tactic.Distill.Sets`, so `@[vcgen_simp]` and
`@[vcgen_rintro]` hold the theorems of core here. `Std.Internal.Order.Automation` and
`Std.WP.Automation` tag them. The module adds them to `@[distill_simp]`
and `@[distill_rintro]`. A toolchain update brings the new theorems of core along,
and a theorem that a later module adds to `@[vcgen_simp]` stays out.

The rule `Prod.forall_intro` stays out. `distill` introduces a pair as one variable `c`, whose
components are the reads `c.1` and `c.2`, and `introPairPattern?` introduces the components of a pair
that an assertion matches with a pattern `(i, s)`.
-/

public meta section

open Lean Meta Elab.Tactic.VCGen

namespace Distillery.Tactic.Distill

run_meta do
  let thms := vcgenSimpExt.getState (← getEnv)
  for thm in thms.thms.values ++ thms.fallback.values do
    distillSimpExt.add thm
  for e in (rintroExt.getState (← getEnv)).values do
    unless e.declName == ``Prod.forall_intro do
      distillRIntroExt.add e

end Distillery.Tactic.Distill
