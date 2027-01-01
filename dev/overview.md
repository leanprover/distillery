This file is AI-generated.

# Overview of Distillery

`README.md` introduces the library with an example. This file describes the judgment, the engine
and the modules.

## The judgment

In the triple `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` of `README.md`, the precondition `P` is on the concrete
initial state. The concretization `γ : Concretization` maps abstract assertions to concrete ones,
the return relation `Q` relates concrete results to abstract results, and the exception relation
`E` relates thrown values. The triple is `P ⊑ wrp γ c a Q E`, where

```
wrp γ c a Q E =
  ⨅ Qa Ea, γ.pred (wp a Qa Ea) ⇨ wp c (γ.post Q Qa) (EPostsConcretization.ePosts γ E Qa Ea)
```

is the weakest refinement precondition: the weakest assertion under which every `wp` fact of
`a` transports to `c`. The `pure`, `bind`, `throw` and `tryCatch` laws of `wrp` are the rules a
forward simulation proof applies, one program construct at a time.

## The engine

Three kinds of rules drive a run of `distill`:

* `@[distill]` rules are `Refinement` or `pre ⊑ wrp …` theorems keyed by the concrete program.
  An equation of two concrete programs, or a definition, rewrites the concrete program, as for `@[spec]`.
  A spec is such a rule for one concrete operation, in the namespace `Distillery.RefSpec`. Its
  name follows `Spec` of `Std.WP`: `RefSpec.<op>_<Monad>` holds for every concretization, and
  `RefSpec.<conc>.<op>_<Monad>` for the concretization `<conc>`. The library registers
  `RefSpec.bind`, `RefSpec.kleisli`, `RefSpec.pure_forInStep`, `RefSpec.tryCatch_ExceptT` and
  `RefSpec.tryCatch_Except`, with low priority `RefSpec.pure`, `RefSpec.throw_ExceptT` and
  `RefSpec.throw_Except`, and with priority 50 `RefSpec.throw_exit`.
  `RefSpec.throw_exit` and `RefSpec.throw_ExceptT` have the same key `throw`. A stack without an
  exit layer applies `RefSpec.throw_ExceptT`, and `distill` tries `RefSpec.throw_exit` only when
  `RefSpec.throw_ExceptT` fails. `Distillery/RefSpec/State.lean` registers
  `RefSpec.get_StateT`, `RefSpec.set_StateT` and `RefSpec.modify_StateT`, and `Distillery/RefSpec/Lift.lean`
  registers the specs of `MonadLift.monadLift`. The laws of `wrp`, such as `wrp_pure`, and of the triple, such
  as `Refinement.bind`, hold for every concrete program. The library registers none of them.
  The list of a run names definitions to unfold, such as `prog` in the example of `README.md`, and further rules. It takes
  the entries of the list of `vcgen [...]`: `-foo` erases a rule, `*` adds the local hypotheses, and a
  `Triple` spec applies to the `vcgen` goals of the run.
  `distill_def` registers its theorem `a.synth_spec` with `@[distill]`, so that a later run uses it
  as a rule, for example the refinement of a callee at its call.
* `@[distill_pure]` rules are `PureRefinement` theorems, which relate a concrete value to an
  abstract value under a guard. `abs_add` of that example is one. The declaration
  `@[distill_pure] distill_congr n t` declares and registers the rule `n` that abstracts an
  application `t a₁ … aₙ` to `t x₁ … xₙ`, where `xᵢ` is the abstract value of `aᵢ`.
* `@[spec]` theorems of `vcgen` decompose a concrete step that has no abstract counterpart.

The verification conditions that remain go to the `with` step, a `grind` discharger.

`distill` is a fork of `vcgen`. A script translates the `vcgen` sources of the pinned toolchain,
and a series of ten patches adds the steps of synthesis, the counters of `distill.profile`, and a copy
of the `Sym` unifier for the spec rules.
`dev/vcgen-fork.md` describes the translation and each patch, with a test for each.

## Modules

* `Distillery/Demonic/Basic.lean`, `WP.lean`, `Spec.lean`, `StateT.lean`: the effect
  of abstract programs, the predicate transformers `PredTrans` that are `PredTrans.IsConjunctive`, where undefined
  behaviour (`fail`, a failed `assert`) has weakest precondition `⊥` and an unspecified value
  (`select`, `unknown`) is a demonic choice; the flat order with `fail` at the bottom, the specs,
  `StateT.assert`, and extensionality for `ExceptT κ (StateT σ Demonic)`.
* `Distillery/Demonic/RefSpec.lean`: the triple form `RefSpec.pure_Demonic` of `PureRefinement` in
  `Demonic`. `Distillery/Demonic.lean` imports the five modules.
* `Distillery/Concretization.lean`: `Concretization`, its postcondition reification `post`, the
  state abstractions `ofStateReprT` and `ofStateRepr`, `Concretization.dropState`, identity and
  composition.
* `Distillery/EPostsConcretization.lean`: `EPostsConcretization`, the type of exception relations for
  a pair of exception stacks, and the concrete exception postconditions for an exception relation.
* `Distillery/WRP.lean`: `wrp`, its rules of consequence, and the laws `wrp_pure` and
  `wrp_bind_of_le`.
* `Distillery/Refinement/Basic.lean`: `Refinement`, its notation, the consequence lemmas
  `Refinement.conseq` and `Refinement.weaken_pre`, the laws of `pure` and `bind`, the stutter rules, admissibility, and
  composition of refinements.
* `Distillery/RefSpec/Loop.lean`: the law
  `Refinement.forIn_fixLoop` of fixpoint induction over `FixLoop` loops, and the specs
  `RefSpec.forIn_fixLoop`, `RefSpec.forIn_fixLoop_earlyReturn`,
  `RefSpec.forIn_fixLoop_exit`, `RefSpec.forIn_fixLoop_exit_earlyReturn` and
  `RefSpec.forIn_fixLoop_exit_tail` for every concretization `γ` with `PreservesSup' γ.pred`, and the
  specs `RefSpec.forIn_pure*` of loops over a list, an array or a range, and `RefSpec.forIn'_pure*` of
  loops with membership proofs. The module doc states which spec
  applies to a loop.
* `Distillery/RefSpec/Basic.lean`: the specs of `pure`, `bind`, `>=>`, `throw`, `tryCatch` and `failure`
  with their `@[distill]` registrations, the specs `RefSpec.bind_exit` and `RefSpec.tail_exit` of a call that throws, and the `@[distill_pure]` registration of `PureRefinement.punit`.
* `Distillery/RefSpec/State.lean`: the specs of `get`, `set`, `modify`, `modifyGet` and `read` under
  `ofStateReprT view γ`.
* `Distillery/RefSpec/Lift.lean`: the specs of operations that `ExceptT`, `OptionT`, `StateT` or
  `ReaderT` lifts, and of operations below a concrete-only `ExceptT` or `OptionT` layer.
* `Distillery/PureRefinement/Basic.lean`: `PureRefinement`, the
  refinement of a pure concrete value by an abstract value under a guard, and the lemmas
  `PureRefinement.bind` and `PureRefinement.map` of the `distill_congr` rules. `RefSpec.pure` in `Distillery/RefSpec/Basic.lean` is the spec of `pure` with the premise
  `PureRefinement cv av P R`, registered with `@[distill low]`.
* `Distillery/Order.lean`, `Distillery/WPCont.lean`, `Distillery/FixLoop/Basic.lean`: two laws of Heyting
  lattices, `PreservesSup'`, continuity of `wp` along chains, and loops as least fixed points.
* `Distillery/ExceptT.lean`: the `tryCatch` and `wp` laws of `ExceptT κ m` for a lawful monad `m`, and the
  monotonicity of `tryCatch` in its handler for `partial_fixpoint`.
* `Distillery/Tactic/`: the `distill` tactic, the `sym_simp_synth` tactic, the `synth_def`
  command and its macros `distill_def` and `sym_simp_def`, and the `distill_congr` command
  (`Distillery/Tactic/Distill/Congr.lean`). On a goal `⦃P⦄ c ⪯[γ] (_ : AM AV) ⦃Q; E⦄` the tactic `distill` computes the abstract
  program into the hole and proves the triple, leaving the verification conditions as goals. The
  command `synth_def a xs : T from stmt by tac` runs the tactic block `tac` on `stmt` with a hole
  for `a`, and stores the value of the hole as a definition `a` with the theorem
  `a.synth_spec : ∀ xs, stmt`. The macro `distill_def a xs : T from stmt using [specs] with g` is
  `synth_def a xs : T from stmt by distill [specs] with g`, and it adds `@[distill]` to
  `a.synth_spec`. Rules are `Refinement` or `pre ⊑ wrp …` theorems registered with `@[distill]`,
  keyed by the concrete program. The run rewrites values, hypotheses and verification conditions with the
  `Sym.simp` set `@[distill_simp]`, and destructures binders with the rules of `@[distill_rintro]`.
  Both sets start with the theorems of core's `@[vcgen_simp]` and `@[vcgen_rintro]`
  (`Distillery/Tactic/Distill/SetsInit.lean`). The tactic `sym_simp_synth v [ts]` closes a goal
  `c = ?a` and assigns the `Sym.simp` normal form of `c` to `?a`. Thus
  `sym_simp_def a xs : T from c using v [ts]`, the macro for
  `synth_def a xs : T from c = a by sym_simp_synth v [ts]`, defines `a` as the normal form of any
  term `c`, with the theorem `a.synth_spec : ∀ xs, c = a xs`. The tactic simplifies with the variant `v`
  of `register_sym_simp`, and with the extra theorems `ts` after the `post` simprocs of `v`, as
  `sym => simp v [ts]` does. `Distillery/Tactic/Distill/SymSimpVariant.lean` adds the simprocs
  `beta`, `proj`, `reduce_control` and `ctor_eq` to the language of variants. The demo's steps use
  the variant `kraken` (`demo/Demo/SymSimpSetInit.lean`), with the demo's discharger
  `self_or_grind`.
* `test/`: worked refinements and negative tests.
* `bench/`: the synthesis benchmark harness.
* `demo/`: pipelines from x64 programs to pure functions for `zipWithAdd`, `memmove`, a binary
  search and an in-place reverse with a call, over a stub of kraken's x64 API in
  `demo/Demo/Kraken/`. All four chains have the same layers. The register layer turns the function
  exit into a return, and the binary search returns the value of `rax` there. `demo/Demo/Pure.lean`
  has the specs and the value rules of the last layer, which drops the state under
  `Concretization.dropState`.
  `demo/Demo/BlockLoop.lean` defines the block loop `cfgLoop`, which runs the blocks of a function
  from labels to blocks, whose jumps are exceptions, with its header equations and its termination.
  The `Sym.simp` set `@[block_loop_sym_simp]` (`demo/Demo/BlockLoop/SymSimpSet.lean`) holds the laws
  that push a handler of `tryCatch` into its body.
