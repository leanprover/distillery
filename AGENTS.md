This file is AI-generated.

# Working on Distillery

Distillery is a Lean library for refinement between programs, with the tactic `distill` and the
command `synth_def` that synthesize an abstract program from a concrete one. The macros
`distill_def` and `sym_simp_def` expand to `synth_def` with the tactics `distill` and
`sym_simp_synth`. `dev/overview.md` explains the judgment, the engine and the modules. This
file explains how to develop the repository.

## Build

Run every build in a capped scope, so that a runaway elaboration cannot take the machine down:

```
systemd-run --user --scope -p MemorySwapMax=0 -p CPUWeight=50 --quiet timeout <s> lake build
```

| Target | Command, in the scope above |
|---|---|
| library | `lake build` |
| tests | `lake build DistilleryTests` |
| bench | `lake build` in `bench/` |
| demo | `lake build` in `demo/` |

Before a commit, all four targets build and `scripts/sync-vcgen.py --check` passes. The demo builds
without external projects, so it belongs to every check, also to the ablation of the patch series.

`lean-toolchain` pins the toolchain. Do not change it without an explicit request. The demo builds
on `demo/Demo/Kraken/`, a stub of kraken's API. It has kraken's definitions where their bodies use
only what the stub has, opaque constants for the other operations, and axioms that state kraken's
theorems. A new use of kraken's API adds kraken's definition when its body fits the stub. A property
that the demo needs of an opaque constant is an axiom with kraken's statement.

## Tests

`test/README.md` states the rule. In short:

- Every fixed bug of the engine or of the framework gets a minimal test in
  `test/DistilleryTests/Regress`, on the toy machine `DistilleryTests.Setup.Blocks`, without kraken.
  Its module doc names the bug.
- Every test states its purpose in its module doc. A test that guards a deviation of the patch
  series names that deviation, and `dev/vcgen-fork.md` names one such test for each deviation.
- The tests build with `sym.debug` on.
- A feature that only the demo exercises gets a test here first.

## The engine and its patch series

A mechanism of core vcgen that the engine needs works the same way in the engine, in the
translated and in the hand-written modules. A mechanism that differs states its reason in
`dev/vcgen-fork.md`.

The engine does not backtrack. It commits to the spec of the highest priority whose rule applies,
and the premises of the rule become goals of the worklist. A loop that saves the state, tries a
spec, a rule or an entry, and restores the state on failure needs one of two conditions: core vcgen
has the same loop, or the maintainer approves that loop explicitly. Resolve an overlap of specs or
rules by priorities or by narrower keys.

`Distillery/Tactic/Distill/` has two kinds of modules:

- **Translated modules** (`Driver`, `Entails`, `Frontend`, `JoinPoint`, `RuleCache`, `RuleConstruction`,
  `Solve`, `SpecDB`, `Vendor/SpecAttr`, `Vendor/SymUnify`, `Vendor/Util`): `scripts/sync-vcgen.py` derives them from the sources of
  the toolchain by the translation table of `dev/vcgen-fork.md`, then applies
  `patches/vcgen/series`. Every other change in these modules is a deviation.
- **Hand-written modules** (`AbstractLet`, `Command`, `Congr`, `Consequence`, `DeadCode`, `HolePattern`, `Holes`,
  `Hypotheses`, `Profile`, `PureRefinement`, `Sets`, `SetsInit`, `Shim`, `Split`, `SymSimpVariant`,
  `WRPApp`): ordinary code, outside the series.

A function with a counterpart in core is core's function with a patch, so that a change of core
appears in the diff or as a conflict. If the counterpart is in no translated module, add its module to
`MODULES` of `scripts/sync-vcgen.py`, or add its name to `COPIES` if the module defines types or attributes
that both engines share. A function without a counterpart belongs to a hand-written module,
and the patch contains only the call.

To change a translated module:

1. Edit the module, build, and run the tests.
2. If the change belongs to an existing deviation, run `scripts/refresh-patch.py <patch>` to
   rewrite that patch from the tree.
3. If it is a new deviation, add a patch to `patches/vcgen/` and a line to `series`, a section to
   `dev/vcgen-fork.md` with intent, change and acceptance, and a test whose module doc names the
   deviation.
4. Run `scripts/sync-vcgen.py --check`. It fails when the translation and the series do not
   reproduce the committed tree.

`scripts/sync-vcgen.py` with no argument regenerates the tree in place, and `--raw <dir>` writes the
translation without the patches.

### Ablation

The series contains only deviations that a test or a compile dependency needs. To check this after
a toolchain update or a large change:

1. Split the difference between the raw translation and the tree into single-change units.
2. Revert each unit alone to the raw translation, and run the library, the tests and the demo.
3. For the units that do not compile alone, revert the units of one feature together.
4. Drop every unit or group whose reversion passes everything and does not slow the bench. A unit
   that only the demo needs stays, and gets a regression test in `test/DistilleryTests/Regress`.
5. Regenerate the patches as the differences between consecutive trees, one deviation at a time,
   and update the acceptance lines in `dev/vcgen-fork.md`.

Run the reversions in parallel worktrees, each with its own `.lake`.

### Toolchain updates

`dev/vcgen-fork.md` describes the procedure in its section "Maintenance".

## Bench

Run each bench case under a short timeout. A case that takes more than 10 s at `n = 2000` is a
failure, not a measurement. The wall times vary by a factor of 2 between runs under load, and the
instruction counts by less than 1 %, so compare instructions. `scripts/bench-record.py` records
them in `bench/results.csv` and compares two commits (`dev/bench.md`, section "Recording").

## Conventions

- Prose in comments, docstrings and documents follows the rules of Simplified Technical English:
  short sentences, one instruction each, active voice, no hedges. Describe what exists, without
  contrast to rejected alternatives, and without references to pull requests or issues.
- No docstrings on theorems. Name no instances.
- Reuse library lemmas and combinators before a new definition. Prove against the simp and `grind`
  lemmas of a definition, not by unfolding it.
- In `SymM` code, build goal and proposition terms with the `SymM` builders (`mkAppNS`,
  `mkConstS`, `shareCommon`, …), never with `Meta.mkAppM` and similar.
- Avoid `decide`, except `decide +kernel`.
- Every file of `Distillery/` is a module of the module system. A hand-written module opens
  `public section` after its imports. A definition is `@[expose]` if a `rfl` statement, an exposed
  definition or another module unfolds it. Code that an attribute runs at elaboration time, such as
  an elaborator or an unexpander, is `meta`.

## Library additions

- A lemma states the most general form that its proof supports. A form for one state, one monad,
  one concretization or one exception layer is no addition when a general lemma covers it.
  Instantiate the general lemma at the use site.
- A meaning has one statement. Two lemmas whose types differ only in fixed, applied or curried
  arguments, or in the layers of the monad, state one meaning. Keep the general lemma and delete the
  variants.
- A spec exists once for each program form that the engine matches. Specs for the forms `c >>= k`
  and `c` are different specs, because the rule matcher keys on the program.
- A spec states the obligation for its continuation as `wrp` in its precondition, as `Spec.bind` of
  `vcgen` does with `wp`. For `getVar x >>= k`, the precondition is
  `fun s => s.locals x ≐ᵥ v ∧ wrp memOf (k v) b Q E s`. A spec has a premise `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`
  only if matching its conclusion determines `P`, as for the invariant `I` of `RefSpec.cells`.
- A test or a demo does not restate a library lemma as a wrapper.
- A user-facing statement is a `Refinement` triple `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄`. `wrp` is the form of the
  engine and of the proofs inside the library.
- A name states what is specific about the lemma, such as `ext_wp_Demonic`.
- Each declaration lives with its subject: the primitives; their `wp` and the `_eq` lemmas; the
  specs; the RefSpecs. General theory does not go into the library of one monad.
