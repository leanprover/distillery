This file is AI-generated.

# Tests

Run the suite with

```
lake build DistilleryTests
```

The library `DistilleryTests` builds every test module with `sym.debug` on. A failing `#guard_msgs`
or a failing `distill` run is a build error.

## Rule

Every test states its purpose in its module doc: the behaviour it pins, and the bug or the
deviation of `patches/vcgen/series` that it guards. A test uses the smallest setup that shows the
behaviour and imports no kraken. Every fixed bug of the `distill` engine or of the refinement
framework gets such a test in `DistilleryTests/Regress`. Every deviation has at least one test,
which `dev/vcgen-fork.md` names.

## Commands

The tests state their synthesis steps with the macros `distill_def` and `sym_simp_def`. A test that
runs more than one tactic on the goal uses `synth_def … by tac`. `DistilleryTests/SynthDef.lean`
pins the expansion of the macros: the declaration ranges, the attribute `distill` on `a.synth_spec`
and the error of a failed run.

## Setup

`DistilleryTests/Setup/Blocks.lean` is a toy block machine: the concrete state has a register `r` and
a zero flag `zf`, the abstract state is the register alone, a block program runs in
`BlockM σ := ExceptT Lbl (StateT σ Demonic)`, and a list of keyed cells runs through `cells`. Its
`@[distill]` rules cover a decrement that writes the flag, a jump on the flag, a register write,
and the list of cells, whose abstract program is a function `F` of the key. So a test reaches value
carrying, continuation holes and holes at closed keys with a few lines.

## Tests in the demo

The kraken-free suite has no machine memory, so tests of stack accesses live in the demo, which
imports kraken. The modules `Loops`, `Regs` and `Frame` of `demo/Demo/Tests/StackFrame/` pin the
instruction-level synthesis and the structuring, the register layer and the frame layer of leaf
functions that push and pop words and 16-bit values, reserve a local area with `sub rsp`, spill
words and bytes at unaligned offsets, and use the red zone below `rsp`. Build them with
`lake build Demo.Tests.StackFrame.Frame` in `demo/`.

`demo/Demo/Tests/BlockLoop.lean` pins the header equation of the block loop `cfgLoop` of
`demo/Demo/BlockLoop.lean` and the structuring of small block functions by `sym_simp_def`. Build it with
`lake build Demo.Tests.BlockLoop` in `demo/`.
