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

The following example abstracts a program over `UInt64` to a program over `Nat`, proves a property
of the program over `Nat`, and transports the property back to the program over `UInt64`. The
program `prog` adds three numbers:

```lean
def prog : Demonic UInt64 := do let a ← pure (7 : UInt64); let b ← pure (a + 7); pure (b + 7)
```

`distill_def` defines the abstract program `progN` by the refinement that `progN` satisfies:

```lean
distill_def progN : Demonic Nat from
  ⦃(⊤ : Prop)⦄ prog ⪯[Concretization.id] progN ⦃(⌜UInt64.toNat · = ·⌝)⦄
  using [prog]
```

The triple `⦃P⦄ c ⪯[γ] a ⦃Q; E⦄` states that under the precondition `P`, the concrete program `c`
refines the abstract program `a`. In the triple of `progN`, the relation `Q` requires that
`UInt64.toNat` maps each result of `prog` to the result of `progN`. The tactic `distill`
synthesizes `progN` and proves the triple as `progN.synth_spec`. `#print progN` shows the
synthesized program:

```lean
def progN : Demonic Nat := do
  let x ← do Demonic.assert True; pure 7
  let x ← do Demonic.assert (x + 7 < 2 ^ 64); pure (x + 7)
  Demonic.assert (x + 7 < 2 ^ 64)
  pure (x + 7)
```

A proof about `progN` must establish the condition of each `Demonic.assert`, that is, that no
addition of `prog` overflows. `vcgen` proves that `progN` returns `21`:

```lean
theorem progN_spec : ⦃(⊤ : Prop)⦄ progN ⦃fun r => ⌜r = 21⌝⦄ := by
  vcgen [progN]
```

From `progN.synth_spec` and `progN_spec`, `Refinement.transport` derives that `prog` returns a
result `r` with `r.toNat = 21`:

```lean
theorem prog_spec : ⦃(⊤ : Prop)⦄ prog ⦃fun r => ⌜r.toNat = 21⌝⦄ := by
  have h := Refinement.transport progN.synth_spec progN_spec
  vcgen [h] with finish
```

`Refinement.comp` composes refinements, so that a chain of `distill_def` steps leads from machine
code to a pure function.

## Contributing

`AGENTS.md` and the documents in `dev/` explain how to develop Distillery.

## License

Apache 2.0.
