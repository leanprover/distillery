This file is AI-generated.

# The distill fork of vcgen

`distill` is a fork of `vcgen` (`Lean.Elab.Tactic.VCGen`). The fork consists of four parts:

1. modules of `vcgen` that `distill` imports and calls unchanged,
2. modules that a fixed translation table (`T1` to `T7` below) derives from the toolchain: the
   modules of `vcgen`, its frontend, the `Sym` unifier, and single declarations of other modules,
3. a list of deviations, one patch each, in the order of `patches/vcgen/series`,
4. hand-written modules: the goal metadata `WRPApp`, the counterparts `Shim` of the `vcgen` lemmas,
   the holes of the abstract program `HolePattern` and `Holes`, the value solver `PureRefinement`, the functions that the
   patches call (`AbstractLet`, `Consequence`, `DeadCode`, `Hypotheses`, `Split`), the simp and rintro
   sets, `synth_def` and `sym_simp_synth`.

Every change to `vcgen` code that is not in the translation table is a deviation, and this
document lists it with its intent, the place it changes, and its acceptance test.

A function with a counterpart in core is core's function with a patch. So a change of core's function
appears in the generated text or as a conflict of the patch. If a module of core defines only
functions, the whole module is translated, so that each function calls the patched versions of the others. If
it also defines types or attributes that both engines share, as `VCGen/Context.lean` defines `VCGenM` and
`Do/Attr.lean` defines `SpecTheorem`, `T7` copies single functions. A function without a counterpart is in a hand-written module, and the patch
contains its call. Three hand-written functions resemble a function of core. `simpTerm` calls the same
simplifier as `simpJoinTerm` of the translated `JoinPoint`, and an import of `JoinPoint` is a cycle.
`mkERelPointwisePremise` calls `mkPostPointwisePremise` of `RuleConstruction`, with the same cycle.
`withAbstractBranches` abstracts the alternatives of a split as `SplitInfo.withAbstract` does, for a given
condition or given discriminants.

## Layout

| Path | Content |
|---|---|
| `Distillery/Tactic/Distill/` | the translated modules `SpecDB`, `RuleConstruction`, `RuleCache`, `Entails`, `JoinPoint`, `Solve`, `Driver` and `Frontend`, one file for each `vcgen` file it derives from, and the hand-written modules |
| `Distillery/Tactic/Distill/WRPApp.lean` | the goal metadata that `T3` substitutes |
| `Distillery/Tactic/Distill/Shim.lean` | the `wrp` lemmas and functions that `T4` substitutes, with the binder order of their `wp` counterparts, the `@[distill]` attribute, and `Scope` |
| `Distillery/Tactic/Distill/Frontend.lean` | the tactic `distill`, from `Lean/Elab/Tactic/VCGen/Frontend.lean` and the syntax of `Std/WP/Tactic.lean` (section "The frontend") |
| `Distillery/Tactic/Distill/Vendor/SymUnify.lean` | the unifier of `D10`, from `Lean/Meta/Sym/Pattern.lean`, `Lean/Meta/Sym/Apply.lean` and `Lean/Elab/Tactic/VCGen/Util.lean` (`T6`) |
| `Distillery/Tactic/Distill/Vendor/SpecAttr.lean` | the spec functions of `@[distill]`, from `Lean/Elab/Tactic/Do/Attr.lean` (`T7`) |
| `Distillery/Tactic/Distill/Vendor/Util.lean` | `Scope.collectLocalSpecs`, from `VCGen/Context.lean` (`T7`) |
| `patches/vcgen/series` | the order of the deviation patches |
| `patches/vcgen/D<n>-<name>.patch` | one patch for each deviation |
| `scripts/sync-vcgen.py` | regenerates the translated modules from the toolchain in `lean-toolchain` |
| `scripts/refresh-patch.py` | rewrites one patch of the series from the committed tree |
| `scripts/rebase-series.py` | rewrites every patch of the series onto a changed translation table |

`scripts/sync-vcgen.py` copies the source files of the translated modules from the pinned toolchain,
applies `T1` to `T7`, and then applies the patches in `series`. With `--check`, it fails if its
output differs from a committed translated module. Every commit passes this check. So `diff` between
the toolchain source and the committed tree shows exactly the translation and the deviations.

## Imported unchanged

`distill` runs in core's `VCGenM`, with core's `Context` and `State`. The value solver of `D6`
keeps its solutions in the `SymM` extension `pureSolutionsExt`. The translated modules import these
core modules and call their functions:

- `Context`, `Util`, `Reduce`, `BinderName`, `LatticeOp`, `ExcessArgsFrame`, `Simp`:
  phases 1 to 3 of `solve`, `introsExcessArgs`, `runSimp`, `runSubsts`, `cleanupVC`.
- The spec database of `Do/Attr.lean`: the types `SpecTheorem`, `SpecTheorems` and `SpecProof`,
  `SpecProof.instantiate`, `mkSpecExt`, the `@[spec]` attribute. The types are core's because core's
  `Scope` holds the spec database, and the `Scope` of `distill` extends core's `Scope`.
- `SpecDB`: `Pattern.shareCommon`.
- `Do/VCGen/Split`: `SplitInfo` of the split rules.
- `SpecDB`, `Solve`, `RuleConstruction`, `RuleCache`, `Entails`, `JoinPoint`, `Driver`: the `vcgen` goals of the
  worklist (`D1`). A translated module imports its core original as well.
- The `@[spec_invariant_type]` attribute: invariant holes of loop specs.

## The scope

`Shim.lean` defines `Scope`, which extends core's `Scope` by four fields. Each translated module
imports `Shim.lean`, and a name in the namespace `Distillery.Tactic.Distill` takes precedence over
the same name in an opened namespace, so the name `Scope` of the translated text means this
structure. The inherited fields keep their meaning: `specs` is the spec database of the `wrp`
goals, `nextDeclIdx`, `lastLiftedPre?`, `joinPoints` and `eqs` serve the `wrp` goals as in core, and
`substs` serves `D13`. A coercion maps a `Scope` to its core `Scope`, for core functions such as
`runSimp`. The field `core` is the core `Scope` of the `wp` goals of `D1`, the field `pureEnv`
is the environment of the value solver of `D6`, the field `absJoinPoints` holds the abstract side of
each join point of `joinPoints` (`D5`), and the field `symmEqs` holds the hypotheses `h : t = x` (`D14`).
A work item carries one `Scope`.

`Scope.toCore` gives the scope of a `wp` goal: the field `core` with `eqs` and `lastLiftedPre?` of the
`Scope`. These two fields describe the local context and have the same meaning in both engines: an entry
`x ↦ (t, h)` of `eqs` has `h : x = t`. `Scope.ofCore` takes the new `core` and `lastLiftedPre?` back, and the
driver records the equations that core's `solve` introduced by `recordEqs` in `eqs` and `symmEqs`. Each engine
keeps its own `substs`: core rewrites a goal with them, and `D13` empties them after a lift, so that the
value solver meets the variable `v` of an entry in `v + 1`.

For `o = some v` in the local context, core's `solve` reduces
`match o with | some v => … | none => …` in a `wp` goal below a split of a `wrp` goal
(`Regress/WpGoalFacts`).

The translated `solve` calls `scope.collectLocalSpecs goal` at core's place, and the call reaches
`Scope.collectLocalSpecs` of `Vendor/Util.lean`, the copy of core's function. As core's function, it walks the local context from
`nextDeclIdx`, and it extends two fields. A hypothesis `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` or
`pre ⊑ wrp γ c a Q E` becomes a spec at the priority `low`, as core makes a local `Triple` a spec.
The `PureRefinement` hypotheses of a declaration become entries of `pureEnv`. So a branch sees
only the local specs and the entries of its own local context. Core's `solve` collects the local `Triple`
and `pre ⊑ wp …` specs of the `wp` goals in the field `core`. The test `Regress/LocalSpec` pins a
local spec.

## Translation table

`scripts/sync-vcgen.py` applies these rules as regular expressions, in this order. `T1` to `T4`
apply to the modules of `vcgen`, `T5` applies to `Frontend` after `T1` to `T4`, and `T2` and `T6`
apply to `Vendor/SymUnify`. `T7`, `T3` and `T4` apply to `Vendor/SpecAttr` and `Vendor/Util`.

`T1`. Namespaces and names. A public declaration in `_root_`, such as `Pattern.shareCommon` of
`SpecDB`, is core's, and the translation drops it. The namespace `Lean.Elab.Tactic.VCGen` becomes
`Distillery.Tactic.Distill`, and each translated module opens `Lean.Elab.Tactic.VCGen`. Four rules
qualify the names that this open makes ambiguous: `open Lean.Elab.Tactic.Do in` hides `VCGenM`, the
types `Context` and `State` in `run` become `Lean.Elab.Tactic.VCGen.Context` and
`Lean.Elab.Tactic.VCGen.State`, and the type `Scope` of `simpJoinTerm` and `mkJoinEq` becomes
`Lean.Elab.Tactic.VCGen.Scope`, the scope of a jump.

`T2`. Module headers. A translated module is a module of the module system, as its source.
`prelude` is removed. The line `module`, the imports and the modifiers `public` and `meta` stay.
After the imports and the module doc, `public section` makes every declaration public, also a
declaration that a patch adds. `Frontend` holds only code that runs at elaboration time, such as
the elaborator of the tactic, and its section is `public meta section`. In `Frontend`, an import of
a module `M` of `Distillery` becomes `public import M` followed by `public meta import M`, and every
other import becomes `public meta import M`. A client of `Frontend` elaborates against the
declarations of the library and of the engine. Each translated module imports
`Distillery.Tactic.Distill.Shim`, and an import of a translated sibling imports the translated
module as well, with the modifiers of the import of the sibling.

`T3`. Goal metadata. `WPApp` becomes `WRPApp`, and `isWPApp?` becomes `isWRPApp?`, which
recognizes `wrp` with its 22 arguments followed by the excess state arguments. The accessors keep
their names:

| Accessor | `WPApp` | `WRPApp` |
|---|---|---|
| `prog` | the program `x` | the concrete program `c` (the abstract program is `abs`) |
| `post` | the postcondition | the return relation `Q` |
| `eposts` | the exception postconditions | the exception relation `E` |
| `Pred` | the assertion type | the concrete assertion type `CPred` |
| `M` | the monad | the concrete monad |
| `instWP` | the `WP` instance | the concrete `WP` instance |

The program index `7` of `wp` becomes `WRPApp.progIdx`, and the 7 arguments of `wp` before the
program, `info.args.take 7`, become `info.lemmaPrefix`: the 18 arguments of `wrp` before `c`, and
`a`.

`T4`. Lemmas and functions. Each name in the left column becomes the name in the right column. The
lemmas and the cached rule `refinementIntroRule` are in `Shim.lean`:

| `vcgen` | `distill` |
|---|---|
| `Std.WP.Triple.intro` | `Distillery.Refinement.intro` |
| `Triple` | `Distillery.Refinement` |
| `unfoldTriple` | `unfoldRefinement` |
| `(← read).backwardRules.tripleIntro` | `(← refinementIntroRule)` |
| `WP.wp_mono_post_le` | `Distillery.wrp_mono_post_le` |
| `WP.wp_mono_epost_le` | `Distillery.wrp_mono_erel_le` |
| `WP.wp_mono_bot_le` | `Distillery.wrp_mono_bot_le` |
| `Std.WP.wp_le_wp_of_eq` | `Distillery.wrp_le_wrp_of_eq` |
| `tripleToWpProof?` | `refinementToWrpProof?` |
| `` `Triple` or `⊑ wp` `` (in an error) | `` `Refinement` or `⊑ wrp` `` |
| `specThm.instantiate` | `SpecAttr.SpecTheorem.instantiate specThm` |

Core's `SpecTheorem.instantiate` brings a spec into the form `pre ⊑ wp …` by `tripleToWpProof?`.
The translated `SpecTheorem.instantiate` of `SpecDB` calls `refinementToWrpProof?` of `Vendor/SpecAttr.lean`
instead, which brings a `Refinement` spec into the form `pre ⊑ wrp …` by the field
`Refinement.le_wrp`, built from the arguments of the spec's type. So `@[distill]` and `distill [h]`
register a `Refinement` spec as it is, as `@[spec]` and `vcgen [h]` register a `Triple` spec.

The call `specThm.instantiate` names the translated function explicitly. Dot notation resolves
`specThm.instantiate` in the namespace of the type of `specThm`, and that type is core's
`SpecTheorem`, so dot notation reaches core's function. The name `SpecAttr.SpecTheorem.instantiate`
resolves in the current namespace `Distillery.Tactic.Distill` first, so it reaches the translated
function. The other functions of `SpecDB` are core's functions with their core bodies, and the
translated modules reach either copy.

`T5`. The frontend. `Frontend` receives the two `vcgen` syntax declarations of
`Std/WP/Tactic.lean`, the tactic and the `grind` step, after its line
`open Lean.Elab.Tactic.VCGen`. Their syntax kinds become `distillTac` and `Grind.distillTac` in the
namespace `Distillery.Tactic.Distill`. The other declarations of `Std/WP/Tactic.lean`, such as the
category `vcgenDischarge` and the syntax `invariantAlts`, stay core's, and `distill` uses them. The
attributes `builtin_tactic` and `builtin_grind_tactic` become `tactic distillTac` and
`grind_tactic Grind.distillTac`, and `register_builtin_option` becomes `register_option`. The word
`vcgen` becomes `distill` in the string literals, in the syntax declarations and their docstrings,
in the quotations `vcgen%$tk`, and in the names `evalSymVCGen`, `elabVCGen` and
`elabVCGenDischarge`. The other docstrings and comments keep the word `vcgen`, as in the other
translated modules. The elaborator name `mvcgen` of `runTacticM` becomes `distill`. Three names
become their counterparts: `vcgenSimpExt` becomes `distillSimpExt`, `getRIntros` becomes
`getDistillRIntros`, and `getSpecTheorems` becomes `getDistillSpecTheorems`. The import of
`VCGen/SimpAttr` also imports `SetsInit`. The type `Context` becomes
`Lean.Elab.Tactic.VCGen.Context`, since `Lean.Elab.Tactic.Context` is in scope as well.

`T6`. The unifier. `Vendor/SymUnify` holds the declarations that `UNIFIER_SOURCES` of
`scripts/sync-vcgen.py` names, with their docstrings, in the order of the toolchain:

- of `Lean/Meta/Sym/Pattern.lean`, the unifier from `uvarPrefix` to `Pattern.unify?`. The types
  `Pattern` and `MatchUnifyResult`, the functions `mkPattern…`, `Pattern.match?` and the structural
  definitional equality `isDefEqMainImpl` with its helpers stay core's. The copy calls the compiled
  `isDefEqMain` of core through its symbol `lean_sym_def_eq`.
- of `Lean/Meta/Sym/Apply.lean`, `mkValue`, `getNewGoal?`, `collectNewGoals` and
  `BackwardRule.apply`.
- of `Lean/Elab/Tactic/VCGen/Util.lean`, `BackwardRule.applyChecked`.

The module keeps the header, the imports, the module doc and the namespace of `Pattern.lean`. It
imports the three source files and the imports of the other two, and the modules
`UNIFIER_IMPORTS` of the names that `T6` qualifies, `Sym.inferType` and `Sym.isOffset?`. A
module that two source files import is imported once, at its first place, and publicly if one of
the source files imports it publicly. A change of the toolchain outside
the named declarations does not change the module. If the toolchain has no declaration of the
list, the script fails. The namespace `Lean.Meta.Sym` becomes `Distillery.Tactic.Distill.SymUnify`,
which opens `Lean Meta Sym`. Core resolves some names through its namespace or by dot notation, and
the copy names its own function or the function of `Sym` instead: `isOffset?` and `inferType`
become `Sym.isOffset?` and `Sym.inferType`, `pattern.isInstance` becomes
`Pattern.isInstance pattern`, `rule.pattern.unify?` becomes `Pattern.unify? rule.pattern`, and
`rule.apply g` becomes `BackwardRule.apply g rule`. `Lean.Meta.Sym.BackwardRule.applyChecked`
becomes `BackwardRule.applyChecked` under `open Lean.Elab.Tactic.VCGen in`.

`T7`. Copied declarations. Each module of the table `COPIES` of `scripts/sync-vcgen.py` holds the
declarations that the table names, with their docstrings, in the order of the table, under the imports of
the table:

- `Vendor/SpecAttr`, of `Lean/Elab/Tactic/Do/Attr.lean`: `tripleToWpProof?`, `progArgIdx?`, `selectProg`,
  `mkSpecPatternFromExpr`, `mkSpecTheorem`, `mkSpecTheoremFromConst`, `mkSpecTheoremFromLocal` and
  `mkSpecTheoremFromStx`. If the file declares a name in several namespaces, the last one counts, which is
  the declaration of `Lean.Elab.Tactic.VCGen`.
- `Vendor/Util`, of `VCGen/Context.lean`: `Scope.collectLocalSpecs`.

The modifier `private` is removed. `Triple` with its 11 arguments becomes `Distillery.Refinement` with its
23, `wp` becomes `Distillery.wrp`, `Triple.le_wp` becomes `Refinement.le_wrp`, and the binder `x` of the program
in `progArgIdx?` becomes `c`. If the
toolchain has no declaration of the list, the script fails.

## The frontend

`Frontend` is the translation of core's `VCGen/Frontend.lean` together with the `vcgen` syntax of
`Std/WP/Tactic.lean` (`T5`). So the positions `stx[i]` of `parseArgs` and the quotation patterns
of `elabDistill` follow the syntax of the toolchain. The frontend has core's two entry points: the
`grind` step `distill` (`evalSymDistill`, core's `evalSymVCGen`), and the tactic `distill … with g`
(`elabDistill`, core's `elabVCGen`), which runs the `grind` step `distill … <;> g`.

Six deviations change the frontend:

- `D1`: `mkContext` fills two spec databases, `@[distill]` for the `wrp` goals and `@[spec]` for
  the `wp` goals.
- `D2`: no clause `frames`, no frame procedures, and no `Std.Do` check.
- `D5`: the tactic unseals the hole of the abstract program before the run, and checks
  its scope after the run.
- `D6`: the `grind` step records the context of the hole for the value solver.
- `D9`: the run counts its steps under `distill.profile`.
- `D11`: the option `distill.maxExponent`, no warning about the experimental status, no
  `tactic_alt` attribute, and the program type of a `Refinement` goal.

The test `Until` pins `until`. The test `DistillArgs` pins `-foo`, `*`, `simp [...]`, `with`, the
`grind` step `distill`, `stepLimit`, `debug` and a core spec in the list.

## Deviations

The series applies `D1` to `D15`, in this order, to the sources of the toolchain in
`lean-toolchain`. Each deviation is in the series because a test fails without it, or because
the code of a later deviation does not compile without it, or because the bench
takes significantly more instructions without it. The acceptance of a deviation names that
dependency, the bench case, or a test that fails without the deviation. The module doc of the test
names the deviation.

### D1. One worklist for `wrp` and `wp` goals

**Intent.** A concrete step without an abstract counterpart is decomposed by `vcgen`'s own rules
and `@[spec]` database.

**Change.** `work` sends a goal `pre ⊑ wp …` to `vcgen`'s `solve` with the field `core` of the
scope of the work item and the facts of its local context (`Scope.toCore`), and stores the core scope
that `solve` returns (`Scope.ofCore`). A backward
rule that assigns a metavariable of the goal, such as the hole of the abstract program, also
returns the arguments that its unification leaves open, such as the abstract continuation `?a₂` of
`RefSpec.bind`.
`work` skips a goal whose type is no proposition: the goals of the other premises assign it.

The frontend fills the two spec databases of the scope. `mkContext` reads `@[distill]` for the
field `specs`, which serves the `wrp` goals, and `@[spec]` for the field `core`, which serves the
`wp` goals. Each entry of the list is elaborated once. A `Refinement` or `pre ⊑ wrp …` spec
(`mkSpecTheoremFromConst`, `mkSpecTheoremFromLocal` and `mkSpecTheoremFromStx` of `Vendor/SpecAttr.lean`) goes
to the first database, a `Triple` or `pre ⊑ wp …` spec (core's functions) to the second, and every
other entry is a simp lemma of both. `-foo` erases `foo` from both databases.

The worklist also distills dead code (`DeadCode.lean`). In `(do let _ ← get; throw "e") >>= fun _ => pure 2`, the rule
for `throw` proves its goal without the postcondition, so no rule assigns the hole of the abstract
continuation of `pure 2`. `applySpec` records a candidate, the goal `∀ cv av ss, Q cv av ss` of the
dropped postcondition `Q` (`recordDeadPost`). After the worklist is empty, `work` runs each
candidate with a hole that is still open, since another branch can reach the hole first, and
repeats. A candidate runs in the scope of the goal that recorded it. It is a dead work item: its proof is discarded, and `emitVC` cleans up its
verification conditions, which assigns the holes of their equations, without recording them.

A branch whose hypotheses simplify to `False` is dead code as well. For the premise
`b = false → wrp γ y ay Q E s` of a rule and the value `b := true`, the simplification of the goal
`true = false → ⊤ ⊑ wrp γ y ?ay Q E s` closes it. `recordVacuous` records the candidate
`⊤ ⊑ wrp γ y ?ay Q E s`, which is the goal without the propositions among its binders. A premise
`b = false → ⦃P⦄ y ⪯[γ] ay ⦃Q; E⦄` gives the candidate `⦃P⦄ y ⪯[γ] ?ay ⦃Q; E⦄`. The split of
`if true = true then x else y` closes the `else` branch the same way. So the abstract program keeps
both branches of the concrete program, and the hole of each branch gets the abstract program of the
branch.

The `grind` step of `with` closes a branch whose hypotheses contradict each other, such as the `none`
arm of `do let a ← pure (some 3); match a with | some v => pure v | none => pure 0`. `work` records
the goal of this branch as a candidate (`recordDead`). A candidate and its subgoals skip the `grind`
step, which would close them by the same contradiction.

A candidate also records the abstract and the concrete result types of the program that dropped
`Q`. In `fail >>= fun _ => throw "f"` with `fail : EM String := throw "e"`, `RefSpec.bind` gives the
abstract part `?x : EM ?AV`, and `RefSpec.throw_ExceptT` assigns `?x := throw "e"` with no value of type `?AV`. Before `work`
runs a candidate, it assigns an open abstract result type, here `?AV := String`, by `isDefEqS`.

**Acceptance.** The call of core's `emitVC` needs the import of core's `Driver`. Tests:
`DistillArgs` for a core spec in the list, `ForkTracer`, `Regress/DeadCode`,
`Regress/ThrowResultType` for the default of the abstract result type,
`Regress/VacuousBranch` for a vacuous branch, `Regress/ContradictoryBranch` for a branch with
contradictory hypotheses, and `Regress/FailedRuleUndo` for the goals without
a proposition.

### D2. No frame rules

**Intent.** A `distill` goal is a `Refinement`. It has no frame operator and is no goal of
`Std.Do`, so the forked modules carry no frame machinery and the frontend has no `Std.Do` check.

**Change.** `RuleConstruction`, `RuleCache` and `Solve` lose `mkFrameBackwardRule`, its cache, the
frame alternatives of `applySpecs`, the conjunctivity check of `applySpec`, and the `let` binders of
the frame callbacks. `Frontend` loses the clause `frames` of both syntax declarations,
`elabFrameDB`, the frame procedures and the frame database of the context, the error for an
unmatched `frames` alternative, and `checkStdWPGoal`.

**Acceptance.** The frame code does not type-check against `WRPApp`. The clause `frames` of the
frontend has no frame rules to apply.

### D3. Rule construction for `wrp` specs

**Intent.** A spec rule takes the concrete side of the goal verbatim, as core does. The return
relation and the exception relation bind a concrete and an abstract value.

**Change.** `tryMkBackwardRuleFromSpec` binds the return relation over the abstract and the concrete
value, and takes the goal's concrete prefix verbatim. A fixed exception relation of the spec is
weakened to the goal's relation by `wrp_mono_erel_le`, which holds because `ePosts` of every
`EPostsConcretization` is monotone in the relation. `decomposeProdRel` builds one pointwise VC for
each component of the relation. A component binds the concrete exception and a second value: the
abstract exception for `εc → εa → σ → Prop`, and the abstract return value for the exit layer
`εc → AVal → σ → Prop`.

The schematic prefix (`WRPApp.schematic`) is the goal's prefix with four arguments of the abstract
side replaced, by metavariables or by terms over them, which become rule parameters: the abstract
value type `AVal`, the abstract `WP` instance, the `EPostsConcretization` instance, and the abstract
program. The rule cache extends core's key, the spec proof,
the concrete `WP` instance and the number of state arguments, by the concretization `γ`. The
unification of `γ` with the concretization of the spec instantiates the spec, such as `?view` in
`ofStateRepr fun s => ?view s.dmem`, and a spec whose precondition has `wrp γ' …` changes `γ` inside a run
(`Regress/TwoConcretizations`). The split rule and the rule of consequence have `γ` as a parameter
(`WRPApp.schematicConcretization`). So a rule serves every goal with the same concrete side. The abstract program is the hole that the rule fills (`D4`). The abstract value
type differs between goals of the same concrete program, and it is open when a hole such as the
continuation `?a₂ : EM ?AV` of `RefSpec.bind` is the abstract program. The abstract `WP` instance
`instWPOfMonadicWP m APred AEPosts po epo inst ?α` takes the abstract value type as its last
argument, so it is rebuilt over `?α`. Its orders `po` and `epo` are `CompleteLattice.toPartialOrder`
of the goal's complete lattices, so that the instance of the rule is the goal's instance
syntactically, and the matcher does not unfold an order at each application
(`Regress/SchematicOrder`). Every other abstract `WP` instance of the goal, such as
`StateT.wpInst`, becomes a metavariable, and the unification with the spec assigns it. Each head of
an `EPostsConcretization` instance binds the abstract value type after the binders that do not
depend on it, so the goal's instance is rebuilt over `?α` with the same heads. The exception
relation type `ERels` of the exit layer depends on `?α`, and it comes from the type of the rebuilt
instance. The other arguments of the abstract side, such as `γ` and the abstract assertion type,
come from the goal that builds the rule. An abstract program type that is not of the form `m AVal`
stays as the goal spells it.

The rule unifies each argument of the spec's `wrp` application with the goal's schematic prefix,
and the instances at default transparency. For a spec with the exception postcondition `⊥`, the
rule applies `wrp_mono_bot_le` to the prefix of the goal, as the other monotonicity lemmas.

The proof of the rule carries a type hint: the type of its pattern, after `Sym.preprocessType`. An
instance in the type of the proof can spell the empty exception stack `Std.WP.EStackEnd`, and
the pattern and the goals spell it `PUnit`. With the hint, each application of the rule has the
goal's spelling, and the kernel compares the two spellings once for the rule. A rule whose proof
type is already its pattern type has no hint.

**Acceptance.** Tests: `Regress/BareExceptionRelation`, whose spec does not apply when a fixed
exception relation is matched structurally, `Regress/StateExceptionRelation` for a fixed relation
over a state, `Regress/BotExceptionRelation` for the exception postcondition `⊥`,
`Regress/ConcreteOnlyExceptionRelation` for a fixed relation of a concrete-only layer,
`Regress/HoleScope` for the return relation, `Regress/Split` and `WordAbsEngine` for the
schematic prefix, `Regress/SchematicOrder` for its orders, and `Regress/RuleTypeHint` for a rule
with and a rule without the type hint. Bench: without the type hint, the
kernel unfolds `PartialOrder.rel` 1602 times instead of 1124 on `Loop` at `n = 240`, and takes 29 %
more instructions on `AddSubCancelDeep` and 15 % more on `WordAbsVal`.

### D4. Schematic abstract program in a refinement spec

**Intent.** A spec applies to a goal whose abstract program is a hole.

**Change.** The conclusion of the rule built from such a spec has the schematic abstract program
of `D3`, so the rule does not capture the goal's hole. An equation spec gets a schematic return
relation over the concrete and the abstract value.

**Acceptance.** Tests: `Regress/CalleeSpec`, `Regress/InnerException`.

### D5. Synthesis holes in their context

**Intent.** The run fills a hole of the abstract program only with terms in the hole's context.

**Change.** The module `Distillery/Tactic/Distill/Holes.lean` states and implements the solution of a
hole, and `AbstractLet.lean` the abstract program of a `have` and of a join point. `solve` calls `wpHole?` before the other steps on a program. For the goal at a hole `?F ts`, it returns
the goal at a hole `?G ys` with distinct variables `ys`. For the pattern `() (a, b)` it assigns
`?F := fun _ p => ?G p.1 p.2` (`Regress/MixedHole`, `Regress/HolePatterns`). `applySpecs` fills `?G ys` through a
fresh metavariable `?b` of the goal's context (`fillAbstractHole`), once for all candidates, and restores
the state only on a stop without spec (`Regress/NoSpecStop`). `applySpecs` also restores the scope of the
holes that the rule leaves in the filled program (`restoreHoleScope`): they take the context of `?G`,
extended by `ys`, as core's `?H` of a join point has the context of the join point. So a variable that the
run introduced after `?G`, such as a concrete loop value, is outside of every later hole of `?b`, and the
run abstracts it through its entry (`Regress/LoopValueScope`). The variables `ys` are inside of the hole,
such as `a` in the condition `a = n` of an `if` at the start of a body `?fa (a, b)` (`outsideHole?`,
`Regress/PairHoleCond`).

If a `binderNameHint` of the spec names the variables of a tuple `(i, o)`, the program binds the reads by these
names, `fun p => have i := p.1; have o := p.2; ?G i o`, in the encoding of the `do` elaborator
(`tupleReads`, `Regress/InvariantNames`). The names come from the pattern of an invariant such as
`fun c t (i, o) => …`. The variables must be new for the hole: a program binds no reads of its own
arguments. A variable argument with such a name names its binder, so the loop specs take the name of a
loop variable from the concrete body by `binderNameHint a (fc ())` (`Regress/LoopValueScope`).

A hole `?F k` at a closed key `k` waits for all its keys. For the cells `?F 1`, `?F 2` and `?F 3` of
`Regress/ClosedKeySplit`, `closeWaitingHoles` assigns
`?F := fun x => if x = 1 then ?G₁ else if x = 2 then ?G₂ else ?G₃` after the run, where
`Classical.propDecidable` decides the tests. `HoleClause.decide` runs the simp set of the run and
`reduceCtorEq` with an empty cache, since the cache of the run holds results of its own simprocs
(`Regress/KeyTestCache`). If a goal reaches the waiting hole at a pattern without a key, this pattern defines
`?F`, and `closeWaitingHoles` compares the programs at the keys with it (`Regress/PostponedOpenArg`). The run
reads the program of a hole at a second goal and in this comparison. `finishHoles` first gives the
holes of a program without open metavariables an ordinary assignment: the continuation `?k` of a bind occurs
unapplied, and an inner hole can still wait. The worklist is depth-first, so all goals of these inner
holes are done. A program that mentions a variable of the run is an error at this read. The comparison
after the run can assign the program of a goal that stopped without a spec (`Regress/HoleSteps`).
The program of a waiting hole at a key is an `if` on closed conditions. If no spec takes it, or if the
concrete program is a split, `wpSimpAbs?` continues at the branch that the simp set of the run selects
(`Regress/HolePatterns`). The same step reduces the projections of constructors in a given abstract
program, so a spec can state such a projection (`Regress/HoleSteps`). A test
that the simp set leaves open, and two programs that differ, are errors (`Regress/PostponedKeyError`).
An open key is such a case: `?F (some 1)` and `?F (some x)` give no program, in both orders, since `?F` is a
`match` on its argument with a test inside of the `some` branch. The
dead-code candidates of `D1` count a waiting hole as filled, so dead code adds no key to it
(`Regress/PostponedDeadKey`). A hole with a delayed assignment `?G ys := ?b` counts as filled as well
(`Regress/DeadFilledHole`).

The type of one part of the arguments can depend on another part. `mkClause?` checks that the program
`?G (r xs)` has a type, and the test compares two parts of different types by `HEq`: for the keys
`⟨64, 5⟩` and `⟨32, 5⟩` of type `(k : Nat) × BitVec k`, the test of the first key is `a.1 = 64 ∧ HEq a.2 5`.
A variable that the type of `?F` mentions is a constant for `?F`, and the pattern treats it as a key
(`isRigidFVar`, `Regress/HoleTypes`).

A `let` or `have` of a pure value distills into a `let` or `have` of the abstract value
(`wpAbstractLet?`, called by core's `wpLet?`). For `have x := e; b` and an abstract hole, the hole becomes
`have x' := ?e'; ?k x'`. The value solver closes `PureRefinement x ?e' True ?R` for the local
definition `x := e`, and the run continues on `b` and `?k x'` with the entry
`PureRefinement x x' True R`. The abstract type of `x'` and the relation `R` come from the rule that
abstracts `e`. For `let offset := v + 1; set (s + offset)`, the abstract program is
`have offset' := v + 1; set (x + offset')`. If no rule abstracts `e`, the run fails with the error
of the value solver. A `have` in the function of an application, as in `(have x := e; f) a`, stays a `have`
as well (`Regress/BindingForms`). A value that core's `isDuplicable` accepts is substituted, as in core. A full application of the
constructor of a non-recursive structure is duplicable as well if all its fields are duplicable.
`isDuplicable` ignores the parameters of the structure, such as the types `α` and `β` of
`Prod.mk α β a b`, as core's `isDuplicable` ignores the type and the instance of `OfNat.ofNat`. So
the read `have __s := (b, c)` of two loop variables leaves no binding in the abstract program
(`Regress/PairRead`), and neither does `have p := Point.mk s v` (`Regress/StructRead`).

A join point `have jp := fun xs => k xs; body` of the do-elaborator distills into an abstract join
point (`registerJoinPoint`, for each name that core's `isJoinPointName` accepts). A given abstract program
gets no join point: the spec of a jump states one abstract program, and each jump of
`have jp := …; if b then jp 1 else jp 2` meets another branch of the given program
(`Regress/BindingForms`). The value `k` can also be a constant or a partial application, such as
`have jp := store; body`. The abstract hole becomes `have jp' := ?k'; ?B jp'`. Each join parameter
`xᵢ` gets an abstract parameter `xᵢ'` with the entry `PureRefinement xᵢ xᵢ' True Rᵢ`, and a `PUnit`
parameter stays as it is. The goal for `body` receives `jp'` and the spec
`∀ xs ss x₁' h₁ … xₙ' hₙ, ?H xs ss → ⊤ ⊑ wrp γ (jp xs) (jp' xs') Q E ss`, and the goal for the
join RHS is the same entailment for `k xs` and `?k' xs'`. At a jump `jp vs` (`wpJump?`, `abstractJump?`), the value
solver abstracts each argument `vᵢ` to `vᵢ'`, the abstract program becomes `jp' vs'`, and the spec
closes the goal. `finalizeJoinPoint` assigns `?H` as for `vcgen +jp`, before the run reaches the
join RHS. So the run distills the join RHS once: for three consecutive `if`s that update a mutable
variable, the abstract program has three join points, six jumps and one `set`. The holes `?B`,
`?k` and `?k'` take the context of the filled hole extended by its arguments, so that a later split
recognizes the concrete state as outside of the hole.

A split copies its postcondition `Q` into each branch. For `(if c then pure 1 else pure 2) >>= k`,
the postcondition `fun cv av => wrp γ (k cv) (?a₂ av) Q' E` of the `if` contains the continuation,
and each branch would prove `k` again, at its own value. If `Q` contains a `wrp`, `wpWeakenPost?`
applies the rule of consequence before the split. This is a cut with the intermediate assertion `?H`, as a
join point is. The split gets the postcondition
`fun cv av ss => PureRefinement cv av True ?R ∧ ?H cv av ss`, with the goal
`(fun cv av ss => PureRefinement cv av True ?R ∧ ?H cv av ss) ⊑ Q`. Each leaf that reaches `?H`
is a jump (`wpPostJump?`), and `finalizeJoinPoint` assigns `?H` as for a join point. So the run
proves `Q` once, at variables `cv` and `av`, with the entry `PureRefinement cv av True R`. The rule
of consequence is cached for each `WP` instance and number of states, and the split rule stays the
same. A split that jumps to an abstract join point keeps `Q`, since the spec of the join point
states `Q`.

A hole applied to a compound abstract value, such as the continuation `?k (x + 1)` after
`pure (x + 1)` or the handler `?h (x + 1)` after `throw (x + 1)`, is no pattern. The value solver
records each solution `PureRefinement c t True Eq` without a guard. For a compound argument `t` with
such a solution, `generalizeHoleArg?` proves the goal `G[t]` from `∀ y, PureRefinement c y True Eq →
G[y]` at `t` and the recorded proof, and the hole is `?k y`. Under `Eq` the entry determines `y`, so
the new goal says no more than `G[t]`. The continuation then abstracts `set (x + 1)` to `set y`
(`Regress/HoleArg`). The pair `(5, v + 1)` has a key and a recorded solution, and becomes a variable as
well, so the continuation tests no key.

In the frontend, the tactic `distill` and the `grind` step `distill` make the hole of the abstract
program assignable before the run (`unsealAbstractHole`). After the `grind` step
`distill … <;> g`, the tactic `distill` runs `checkHoleScope`, which checks that the program uses
only the variables of the context of the hole. The run assigns the waiting holes before it
returns, so `g` meets them assigned. The step `g` can assign a hole through a
verification condition, so the check follows `g`. The `grind` step `distill` alone does not check
the hole.

**Acceptance.** Tests: `Regress/RuleTieOrder` and `PureRefinement` for
the frontend, `Regress/HoleScope`, `Regress/LoopValueScope`,
`Regress/PairHoleCond`, `Regress/PairRead`, `Regress/InvariantNames`, `Regress/MixedHole`, `Regress/ClosedHoleArg`,
`Regress/ClosedKeySplit`, `Regress/TailReshape`, `Regress/PostponedKeyError`,
`Regress/PostponedOpenArg`, `Regress/PostponedDeadKey`, `Regress/KeyTestCache`, `Regress/HolePatterns`, `Regress/HoleTypes`, `Regress/HoleSteps`, `Regress/DeadFilledHole`, `Regress/HoleArg`, `Regress/FailedRuleUndo`, `Regress/NoSpecStop`, `Regress/Have`,
`Regress/CalleeSpecBinder`, `Regress/CalleeSpecName`, `Regress/JoinPoint`, `Regress/BindingForms`, `Regress/JumpSplit`,
`Regress/Split`. Bench: without the cache of the rule of consequence, `solve` of `MatchSplit`
takes up to 174 % more instructions.

### D6. Pure refinements

**Intent.** A value of the concrete program is refined to an abstract value by the
`PureRefinement` solver of `Distillery/Tactic/Distill/PureRefinement.lean`.

**Change.** The worklist solves the `PureRefinement` subgoals of a rule as soon as the rule returns
them, before it pops another goal. So the premise of a spec is solved before the goal of its
continuation, and the continuation sees the abstract value and the precondition. The solver assigns
its solution `av` to the abstract value of the goal if that is an unassigned metavariable. After
`RefSpec.pure` for `pure (x + 1)`, the continuation hole is `?k (x + 1)`, which
`generalizeHoleArg?` (`D5`) turns into `?k y` (`Regress/PureVal`). Another abstract value `av'` of
the goal meets `av` by `PureRefinement.of_abs_eq`, with the verification condition `av = av'`
(`Regress/ValEq`). The solver takes the environment `pureEnv` of the scope of the goal (section
"The scope"). `emitVC` closes a verification condition `R c x` by `PureRefinement.rel` of an entry
`PureRefinement c x True R` of that environment. So a run without a `with` step closes the
condition `x = x'` under the entry `PureRefinement x x' True Eq` (`Regress/IdentityEntry`,
`Regress/OuterKeys`, `PureRefinement`, `WordAbsEngine`). A hypothesis about a closed term, such as
the state that a precondition fixes to a literal, gives no entry: the rules abstract the term, and
the variable of the entry can be out of the scope of a later hole.
An equation in a verification condition assigns a hole at a pattern (`assignEquations`): for
`?h ea = 0`, the exit relation `b = 0` at a call under `RefSpec.bind_exit`, `?h := fun _ => 0`
(`ThrowingCallee`).

The solver works on a goal `PureRefinement c ?x ?P R` with these rules:

- **Entries.** An entry is a hypothesis `PureRefinement c x True R` of the local context, such a
  hypothesis inside a conjunction, or a component of an entry of a pair (`pureEntries`,
  `Regress/PairRead`). The entry `PureRefinement c x True Eq` of a pair gives the entries of `c.1` and
  `c.2` under `Eq`, and an entry under `ProdRel R S` gives them under `R` and `S`
  (`Regress/LoopVars`). The components of a pair `(a, b)` are entries of the environment, and
  `PureEnv.pairEntry?` derives the entry of `c.1` for a variable `c` on demand. The run meets entries in conjunctions: the postcondition
  `PureRefinement cv av True ?R ∧ ?H cv av ss` of `wpWeakenPost?` (`D5`), and the preconditions of
  callee specs and of `distill_def` statements (`Regress/MixedHole`, `Regress/JoinPoint`). The
  entries are read from the type of the hypothesis in the `simp` normal form of the run. `solve`
  lifts a precondition into a hypothesis without `simp`, and the demo states its register entries
  by the precondition `RegsRel [(.rdi, rdi), …]`, which only `simp` unfolds (`Regress/SimpEntry`).
- **Entries before rules.** The candidates are the entries that match `c`, those in scope at the abstract
  value first and the most recent first among them,
  then the `@[distill_pure]` rules by priority. The variable `x` of an entry is already bound in the
  abstract program, and a rule would compute a second abstraction of `c` without the link to `x`.
  A later read of the state rebinds `c`, so the most recent entry is the current one. An entry from a
  nested program, such as a call, is out of scope after that program (`ValueScope`). Core puts the
  local specs below the global ones, at `eval_prio low`: a local spec of `vcgen` states a fact about a
  program, and chooses no term.
- **First applicable candidate.** The solver applies the first candidate whose rule unifies with
  the goal, and then solves the premises of that rule in order, depth first. A failed premise is a
  failure of the goal, as a failed premise of a spec is a failure of a `vcgen` run. A rule that
  does not unify undoes its own assignments (`Sym.BackwardRule.apply`), so the next candidate meets
  the holes of the goal unassigned (`Regress/PureRuleRollback`).
- **Scope.** The abstract program uses only the variables of the hole's context. `outer` of the
  environment holds these variables. `keys` holds the concrete variable `c` of each entry, and for
  a compound `c` its variables outside `outer`. A rule without premises, such as `abs_refl`, fails the goal when its
  abstract value mentions a variable of `keys`: that value is a concrete variable, and the entry of
  that variable gives its abstract value (`Regress/OuterKeys`, `Regress/IdentityEntry`). An entry
  is exempt, since its abstract value is in scope.

The `grind` step `distill` of the frontend sets `outer` of `pureEnv` to the variables of the
context of the hole.

A condition closes by the entry that states it, and an equation between terms without holes closes by
`rfl` at reducible transparency (`emitVC`). If a program returns the loop value `p` and the other
returns `(p.1, p.2)`, the condition `ForInStep.done a = ForInStep.done (a.1, a.2)` closes by the η
rule of pairs (`Regress/LoopVars`).

**Acceptance.** `D5` uses the solver. Tests: `Regress/IdentityEntry`, `Regress/OuterKeys`,
`Regress/PureRuleRollback`, `Regress/PureVal`, `Regress/ValEq`, `Regress/SimpEntry`.

### D7. Two-sided split

**Intent.** A concrete `if` or `match` splits both programs on the same condition or
discriminants.

**Change.** `mkBackwardRuleForSplit` splits an `ite`, `dite`, `cond` or matcher on both sides, after
`fillAbstractHole` fills the abstract hole. It rewrites the concrete and the abstract split term of
each alternative, so it builds its proof by `SplitInfo.splitWith` directly. The pattern of the rule
has the η-reduced alternatives of a matcher. The splits of an assertion use
`mkBackwardRuleForSplitAt` of core. `wpMatch?` runs `restoreHoleScope` after the split rule
applies. The abstract program is the same split over one fresh
abstract branch per alternative: for a matcher, the same matcher into the abstract program type,
over the pattern variables of each concrete alternative. A matcher that eliminates only into `Prop`
splits the concrete side only. The functions that prepare a split are in `Split.lean`. Before the split, `wpAbstractCond?` abstracts a condition or a
discriminant that mentions a variable outside the context of the abstract hole, such as a value that
the run read from the concrete state: the value solver gives its abstract value `ad` with `d = ad`
under `Eq`, and the concrete program is rewritten to split on `ad` (`ite_congr`, `dite_congr`, or
`congrArg` for a matcher whose motive does not depend on its discriminants). The rewritten `ite`
and `dite` decide `ad` by `Classical.propDecidable`. If the
abstract program is a given split of the same kind, `ad` is its condition or discriminant, and the
rewritten `ite` and `dite` take its `Decidable` instance. For the entry `PureRefinement bc ba True Eq`,
`if bc < n then …` and the given `if ba < n then …` split on `ba < n`. `wpReduceAbs?` first reduces
the head of a given abstract program and substitutes its `have`s: the abstract body
`have i := a.1; if i < n then …` becomes `if a.1 < n then …`, which is a split (`Regress/LoopVars`).
`wpReduceHead?` and `wpReduceAbs?` fold the kernel projections that the reduction of a `match` on a
pair variable leaves (`reduceHeadFold?`). The rewritten `ite` takes the instance of a given `ite` also
if both conditions are equal, since the split rule decides both by one instance.
A given `if` whose condition the simp set of the run decides, as in `if 2 = 1 then a else b`, is no split of
the concrete program if the concrete program is a `match` or a `cond`, or if its condition is another, open
one. `wpSimpAbs?` (`D5`) then continues at the branch.

Before that, `wpMatchChain?` rewrites a matcher whose discriminant `d` mentions such a variable into
a chain of `dite`s, if the matcher has one discriminant, a motive that does not depend on it, no
equation name of it, closed patterns, and at most a final variable pattern. For a word `w`,
`match w with | 0 => A | 1 => B | x => C x` becomes
`if h : w = 0#8 then A else if h : w = 1#8 then B else C w`. Without a variable pattern, the last
alternative is the last `else`. `mkMatchChain` builds the chain and the proof of the rewrite once for
each matcher, from the equations of the matcher, over the parameters, the motive's type, the
discriminant and the alternatives. `wpAbstractCond?` then abstracts each condition `d = pᵢ` under
the relation of the value solver: for `w` with the number `n` under `WordNat`, `w = 0#8` becomes
`n = 0`, and the abstract program is the chain `if h : n = 0 then … else if h : n = 1 then … else …`.
After the split of a hole `?h xs`, the holes of the branches take the context of `?h` extended by
`xs`, so that the split of a later `dite` of the chain recognizes `w` as outside of the hole.

**Acceptance.** Tests: `Regress/Split`, `Regress/GivenSplit`. Bench: without the η-reduction of the matcher alternatives,
the kernel takes 11 % more instructions on `MatchSplit`.

### D8. Existential witness

**Intent.** An existential on the right side of an entailment is solved by synthesis.

**Change.** `solve` turns `pre ⊑ ∃ x, p x` on the `Prop` lattice into `pre ⊑ p ?x`, with `?x` a
fresh hole in the goal's context (`rhsExistsIntro?` of `Holes.lean`, by
`Distillery.Tactic.Distill.le_exists_of_le`). For a tuple type the witness is
the tuple of fresh holes (`mkWitnessHole`), so that a `match` on it reduces.

**Acceptance.** Tests: `Regress/ExistsHole`, `Regress/Lockstep`, `Regress/MixedHole`.

### D9. Counters

**Intent.** The option `distill.profile` attributes the cost of a run to the steps of the engine
(`dev/bench.md`, section "Counters").

**Change.** `Driver` marks the three solvers, `RuleCache` the construction of a spec rule,
`RuleConstruction` the parts of the construction, and `Solve` the application of a spec rule or a
split rule, the filling of the hole, the restoration of the hole scope and the dead-code check. The
`grind` step `distill` of the frontend runs under `Profile.withProfile`. A mark is a call of
`Profile.measure`, or of `Profile.start` and `Profile.stop`, of the hand-written module `Profile`.

**Acceptance.** Test: `Profile`.

### D10. Vendored unifier for spec rules

**Intent.** The instance check of a spec rule compares the instances of the rule and of the goal
after the assignments of the unification.

**Change.** `applySpec` applies the spec rule through the unifier `Vendor/SymUnify` (`T6`), and
the patch changes two functions of it. `processPending` checks the pending expression pairs before
the pending instance pairs. `processPendingInst` instantiates the assigned metavariables of the
goal side `s` by `instantiateMVarsS` before `isDefEqI t s`. Under `distill.profile`,
the counter `unify: distinct instance pair` counts the calls of `isDefEqI` on two distinct
pointers.

**Acceptance.** Test: `Regress/InstancePair`. Bench, with `distill.profile`: on `MatchIota` at
`n = 60`, `apply wrp_get_EM` takes 172 K instructions per call instead of 354 K, and on `Loop` at
`n = 240`, `apply wrp_setC` takes 237 K instead of 398 K.

### D11. The frontend of `distill`

**Intent.** `distill` is a tactic of its own on `Refinement` goals, with its own options and its own
documentation.

**Change.** In `Frontend`:

- The option `distill.maxExponent` takes the place of core's option `experimental.vcgen`, and
  `parseArgs` gives no warning about the experimental status. `evalGround` evaluates a power
  `a ^ n` of literals only for `n` up to `distill.maxExponent`, default `16`, where core uses
  `255`. The simp normal form of a value or a guard becomes text of the synthesized abstract
  program, and `2 ^ 64` is the readable form of the bound of a 64-bit word.
- The syntax of the tactic `distill` has no attribute `tactic_alt`, so the documentation of `vcgen`
  is not the documentation of `distill`.
- `inferProgType?` reads the concrete program type of a `Refinement` goal, where core reads the
  program type of a `Triple`. `parseArgs` infers the program type only for an `until` clause. The
  instance search of `isMonadicWP` costs up to 3 % of the instructions of `solve` in the bench.
- The module doc of `Frontend` describes the goal and the arguments of `distill`.

**Acceptance.** Tests: `PureRefinement` for `distill.maxExponent`, `PureRefinement` and `SynthDef`
for the warning, `Until` for the program type of a `Refinement` goal, and `DistillDoc` for the
attribute `tactic_alt`.

### D12. A lifted `⌜φ⌝` applied to state arguments

**Intent.** The equation of a fixed return relation such as `fun cv av => ⌜cv = av⌝` reaches the
local context as an equation, so that the engine substitutes it.

**Change.** `reduceTopAppliedPre?` also rewrites a precondition `⌜φ⌝ s₁ … sₙ` to `⌜φ⌝`: it folds
`CompleteLattice.ofProp_apply` over the state arguments, as it folds `top_apply` for `⊤ s₁ … sₙ`.
`ofPropPreIntro?` then lifts `φ`, and `D13` substitutes its equations.

**Acceptance.** Test: `Regress/OfPropAppliedPre`.

### D13. Lifted equations

**Intent.** An equation of a lifted precondition rewrites the goal, as the two-sided split of `D7`
needs. An equation among the binders of a postcondition stays a hypothesis, so that the value solver
of `D6` abstracts its variable by the entry of the next binder.

**Change.** `forallIntro?` records the hypotheses `x = t` in `Scope.substs` only for `liftPre`.
After the introduction, `substLiftedEq` of `Hypotheses.lean` rewrites the target by each new entry with
`Lean.Sym.imp_subst`, and `liftPre` removes the new entries from `Scope.substs`.

**Acceptance.** Test: `Regress/LiftedEquations`. Bench: with the entries in `Scope.substs`, the
instructions of `solve` in `X64Array` double for each copied word, 40.6 G at `n = 20`.

### D14. Equations with the variable on the right side

**Intent.** A rule states `t = x` to keep the variable `x` in the goal, such as `cv = c` in
`RefSpec.pure_Demonic`. The value of `x` still reduces a match on `x`. For `pure (some 3)` and the
postcondition `match c with | some v => v = 3 | none => False`, the hypothesis `some 3 = c` reduces
the match to `3 = 3`.

**Change.** `recordEqs` records `h : t = x` in `Scope.symmEqs`, and if no entry of `Scope.eqs` reduces the
match, `reduceMatchByEq?` tries `Scope.symmEqs` and applies `Eq.symm` to `h`. `recordEqs` records no equation `x = y` between two variables, so that an
earlier entry `x = some 3` stays. `Scope.substs` contains only equations `x = t`.

**Acceptance.** Test: `Regress/MatchBoundValue`.

### D15. Pairs stay one variable

**Intent.** The value of the loop variables stays one variable `c`, so that the reads
`have i := c.1; have s := c.2` at the start of a body become `have i := a.1; have s := a.2` in the
abstract body. The abstract loop then has the form that the `do` elaborator gives to `let mut i` and
`let mut s`, and prints with these names.

**Change.** `SetsInit.lean` leaves core's rule `Prod.forall_intro` out of `@[distill_rintro]`, so every pair
stays one variable. Before `forallIntro?` introduces a pair, it calls `introPairPattern?`, which
introduces the components if an assertion about the pair has a pattern `(i, s)`. The solver of `D6`
derives the entry of `c.2.1` from the entry of `c` when a goal mentions `c.2.1` (`PureEnv.pairEntry?`).
`mkPostPointwisePremise` names its binders `c` and `a`.

A hole `?a : A × B` for the loop value becomes `(?x, ?y)` when a goal demands a component of it. A `match` with
the pattern `(i, s)` demands both (`splitHoleDiscr?` of `PairPattern.lean`), and so does the value goal
`PureRefinement c.1 ?a.1 True Eq` (`demandHole?` of `PureRefinement.lean`). For `?a : A × B × C`, the
pattern `(i, q)` gives `(?x, ?q)`.

`missingInvariant` reports a loop without an entry in the `invariants` section.

**Acceptance.** Tests: `Regress/LoopVars`, `Regress/PairRead`, `Regress/LoopInvariant`, `Regress/PairHoleDemand`. Cost: with an entry in the discrimination tree for each
component, a loop with 48 variables takes 32 G instructions, and with `pairEntry?` 3.2 G.

### Covered by core

Core vcgen covers these earlier deviations, which the series no longer contains: the product
binder split and the list membership split, through rintro rules (core's `Prod.forall_intro`,
and list membership rules such as `forall_mem_cons_intro` of `DistilleryTests.Setup.Blocks`, which a
user tags with `@[distill_rintro]`), and the head
reduction of the entailment, through `instantiateGoal?`, which reduces assigned head
metavariables and `match` on constructors.

## Maintenance

On a toolchain update:

1. Update `lean-toolchain` and run `scripts/sync-vcgen.py`.
2. If a patch fails to apply, rewrite the patch from its intent in this document. Record
   whether the hunks applied exactly, applied with an offset, or needed a rewrite.
   If the script names a declaration that the toolchain does not have, update the list
   `UNIFIER_SOURCES` of `T6` or `COPIES` of `T7` from the toolchain sources.
3. If a deviation is now in `vcgen`, delete its patch and its entry.
   If the translation table changes, run `scripts/rebase-series.py <rev>` with the last commit
   `<rev>` of the old table. The script merges each patch onto the new translation, and it stops at
   a conflict that it cannot resolve.
4. Build the four targets of `AGENTS.md` (library, tests, demo, bench), and run
   `scripts/sync-vcgen.py --check`. Record the bench with `scripts/bench-record.py` and compare it
   with the last recorded commit. The bench must not regress.

A new deviation needs an entry in this document, a patch in `series`, and an acceptance test in
`test/`.
