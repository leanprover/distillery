# Distillery

Distillery turns a concrete program into a simpler abstract program, and proves that the concrete
program refines the abstract one. A property that you prove of the abstract program holds of the
concrete program as well.

Distillery is inspired by and a generalization of
[AutoCorres2](https://www.isa-afp.org/entries/AutoCorres2.html).

You use Distillery in three steps:

1. `distill_def` states a refinement whose abstract program is unknown. The tactic `distill`
   synthesizes the abstract program and its proof.
2. `Refinement.comp` chains refinements, for example from machine code to a program over arrays and
   then to a pure function.
3. `Refinement.transport` turns a refinement and a Hoare triple of the abstract program into a Hoare
   triple of the concrete program.

The judgment `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` states that under the precondition `P` the concrete program
`c` refines the abstract program `a`. The concretization `γ` relates the two states, `Q` relates
the return values and `E` relates the exceptions.

## Requirements

Distillery builds on the weakest-precondition theory `Std.WP` and on the tactic `vcgen` of the Lean
toolchain. Read the vcgen chapter of the Lean reference manual first. `lean-toolchain` pins the
toolchain that Distillery needs.

## Installation

Add Distillery to `lakefile.toml`:

```toml
[[require]]
name = "distillery"
scope = "leanprover"
```

## Example

The program `prog` adds numbers of type `UInt64`. `distill_def` abstracts it to a program over
`Nat`:

```lean
def prog : Demonic UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)

distill_def progN : Demonic Nat from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progN ⦃(⌜FunRel UInt64.toNat · ·⌝)⦄
  using [prog]
```

The command defines `progN` and proves `progN.synth_spec`:

```lean
def progN : Demonic Nat := do
  let x ← do Demonic.assert True; pure 7
  let x ← do Demonic.assert (x + 7 < 2 ^ 64); pure (x + 7)
  Demonic.assert (x + 7 < 2 ^ 64)
  pure (x + 7)
```

Each `Demonic.assert` states a condition of the concrete program. Here the condition is that the
addition does not overflow. A property of `progN` holds of `prog` on every run whose conditions hold.

## Contributing

`AGENTS.md` and the documents in `dev/` explain how to develop Distillery.

## License

Apache 2.0.
