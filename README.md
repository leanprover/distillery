This file is AI-generated.

# Distillery

Distillery draws an abstract program out of a concrete one. Each `synth_def` takes a program and
produces a more abstract program, together with a proof that the input refines the output. A chain
of such steps leads from machine code to a pure function, and every property proved of the last
program transports to the first.

Distillery is built on the `Std.WP` weakest-precondition metatheory of the Lean toolchain.

`⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` states that under the precondition `P` the concrete program `c` refines
the abstract program `a`, with the concretization `γ`, the return relation `Q` and the exception
relation `E`.

## Example

`distill_def` states a refinement whose abstract program is a hole, and the tactic `distill`
computes the hole. The test `test/DistilleryTests/PureRefinement.lean` abstracts a chain of
`UInt64` additions to a chain of `Nat` additions:

```lean
def prog : Demonic UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)

distill_def progN : Demonic Nat from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id Prop] progN ⦃(⌜FunRel UInt64.toNat · ·⌝)⦄
  using [prog]
```

The run unfolds `prog`, applies the rule `wrp_bind` at each `>>=` and the rule
`Refinement.pure_rel` at each `pure`. At each `pure`, it asks for an abstract value of the concrete
value. For `a + 7`, the rule `abs_add` abstracts the sum to `x + 7`, where `x` is the abstract value
of `a`, under the guard `x + 7 < 2 ^ 64`. The result is

```lean
def progN : Demonic Nat := do
  let x ← do Demonic.assert True; pure 7
  let x ← do Demonic.assert (x + 7 < 2 ^ 64); pure (x + 7)
  Demonic.assert (x + 7 < 2 ^ 64)
  pure (x + 7)
```

with the theorem `progN.synth_spec : ⦃⊤⦄ prog ⪯[Concretization.id Prop] progN ⦃⌜FunRel UInt64.toNat · ·⌝⦄`.
The guards are part of the abstract program: a `Demonic.assert` that fails is undefined behaviour,
so a property of `progN` holds of `prog` only on the runs without overflow.

## Build

`lean-toolchain` pins the nightly that ships `Std.WP`.

```
lake build
lake test
```

## Developers

`AGENTS.md` explains how to develop the repository. `dev/` holds the developer documents:
`dev/overview.md` describes the judgment, the engine and the modules, `dev/vcgen-fork.md` the fork
of `vcgen`, and `dev/bench.md` the bench.
