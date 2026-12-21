import Demo.Zip.Binary
import Demo.Memmove.Pure
import Demo.Bsearch.Pure

/-!
# From x64 to `Array.zipWith`

The C function

```c
void zipWithAdd(const long *a, const long *b, long *out, long n) {
  for (long i = 0; i < n; i++)
    out[i] = a[i] + b[i];
}
```

compiled by clang with `-O1 -fno-vectorize -fno-unroll-loops` is the kraken program `zipWithAdd`.
Each section below is one step, from the machine code to `Array.zipWith`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open Distillery.StateT (assert)
open scoped Program.WP

namespace Distillery.Kraken.Walkthrough

/-! ## 1. The x64 text -/

/--
info: def zipWithAdd : Program :=
[Directive.instr
    (Instr.regular Width.W64 Width.W64
      (Operation.test (RegOrMem.reg (Reg.low Reg64.rcx Width.W64))
        (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rcx Width.W64))))),
  Directive.instr (Instr.regular Width.W64 Width.W64 (Operation.jcc CondCode.le "LBB0_3")),
  Directive.instr
    (Instr.regular Width.W64 Width.W32
      (Operation.xor (RegOrMem.reg (Reg.low Reg64.rax Width.W32))
        (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rax Width.W32))))),
  Directive.label "LBB0_2",
  Directive.instr
    (Instr.regular Width.W64 Width.W64
      (Operation.mov (RegOrMem.reg (Reg.low Reg64.r8 Width.W64))
        (Operand.regOrMem
          (RegOrMem.mem
            { base := some (RegOrRip.reg Reg64.rsi), idx := some { reg := Reg64.rax, scale := Width.W64 } })))),
  Directive.instr
    (Instr.regular Width.W64 Width.W64
      (Operation.add (RegOrMem.reg (Reg.low Reg64.r8 Width.W64))
        (Operand.regOrMem
          (RegOrMem.mem
            { base := some (RegOrRip.reg Reg64.rdi), idx := some { reg := Reg64.rax, scale := Width.W64 } })))),
  Directive.instr
    (Instr.regular Width.W64 Width.W64
      (Operation.mov
        (RegOrMem.mem { base := some (RegOrRip.reg Reg64.rdx), idx := some { reg := Reg64.rax, scale := Width.W64 } })
        (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.r8 Width.W64))))),
  Directive.instr (Instr.regular Width.W64 Width.W64 (Operation.inc (RegOrMem.reg (Reg.low Reg64.rax Width.W64)))),
  Directive.instr
    (Instr.regular Width.W64 Width.W64
      (Operation.cmp (RegOrMem.reg (Reg.low Reg64.rcx Width.W64))
        (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rax Width.W64))))),
  Directive.instr (Instr.regular Width.W64 Width.W64 (Operation.jcc CondCode.nz "LBB0_2")), Directive.label "LBB0_3",
  Directive.instr (Instr.regular Width.W64 Width.W64 Operation.ret)]
-/
#guard_msgs in
#print zipWithAdd

/-! ## 2. Blocks, synthesized by `distill_def`

`zipWithAddInstr` is a loop over the blocks of the text, one guarded step per instruction, with the flags
cleared and `cmp; jcc` fused into one branch. Each step is a register write `setReg64`, a load into a
register `loadReg 8`, or a store `storeWord 8`. `distill_def` synthesized it and proved: -/

/--
info: @zipWithAddInstr.synth_spec : ∀ [inst : Host] [inst_1 : FunDecls] [Embeds zipWithAdd] (r₀ : BitVec 64) (ra : Int64),
  ⦃ fun s => s.regs.get64 Reg64.rsp = r₀ ∧ s.retAddr = some ra ⦄ zipWithAdd ⪯[ofStateRepr abs] (zipWithAddInstr r₀ ra) ⦃
    fun x x_1 => ⊤; AddrRel r₀ ra ⦄
-/
#guard_msgs in
#check @zipWithAddInstr.synth_spec

/--
info: def zipWithAddInstr : [Host] → BitVec 64 → Int64 → BlockM MachineData Unit :=
fun [Host] r₀ ra =>
  Program.loop zipWithAdd r₀
    (Table.get
      [(none, do
          branch (stayIn r₀) (fun st => CondCode.le.cmp (st.regs.get64 Reg64.rcx &&& st.regs.get64 Reg64.rcx) 0)
              (label "LBB0_3")
          modifyIf (fun x => True)
              (setReg64 Reg64.rax fun st =>
                BitVec.setWidth 64 ((st.regs.get64 Reg64.rax).take 32 ^^^ (st.regs.get64 Reg64.rax).take 32))
          pure PUnit.unit),
        (some "LBB0_2", do
          modifyIf (loadOk 8 (sib 8 Reg64.rsi Reg64.rax 0))
              (loadReg 8 Reg64.r8 (sib 8 Reg64.rsi Reg64.rax 0) fun w x => w)
          modifyIf (loadOk 8 (sib 8 Reg64.rdi Reg64.rax 0))
              (loadReg 8 Reg64.r8 (sib 8 Reg64.rdi Reg64.rax 0) fun w st => w + st.regs.get64 Reg64.r8)
          modifyIf (storeOk 8 (sib 8 Reg64.rdx Reg64.rax 0))
              (storeWord 8 (sib 8 Reg64.rdx Reg64.rax 0) fun st => st.regs.get64 Reg64.r8)
          modifyIf (fun x => True) (setReg64 Reg64.rax fun st => st.regs.get64 Reg64.rax + 1)
          branch (stayIn r₀) (fun st => CondCode.nz.cmp (st.regs.get64 Reg64.rcx) (st.regs.get64 Reg64.rax))
              (label "LBB0_2")
          pure PUnit.unit),
        (some "LBB0_3", exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8) ra)])
-/
#guard_msgs in
#print zipWithAddInstr

/-! ## 3. A structured loop, by rewriting

`sym_simp_def` rewrites the block loop of `zipWithAddInstr` into an `if` and a `repeat'` loop over the
machine state: the jump of the loop block to itself becomes `continue`, and the return ends the
program in both branches. The command proves
the equation `zipWithAddLoops.synth_spec`, so the first refinement carries over to `zipWithAddLoops`: -/

/--
info: @zipWithAddLoops.refines : ∀ [inst : Host] [inst_1 : FunDecls] [Embeds zipWithAdd] (r₀ : BitVec 64) (ra : Int64),
  ⦃ fun s => s.regs.get64 Reg64.rsp = r₀ ∧ s.retAddr = some ra ⦄ zipWithAdd ⪯[ofStateRepr abs] (zipWithAddLoops r₀ ra) ⦃
    fun x x_1 => ⊤; AddrRel r₀ ra ⦄
-/
#guard_msgs in
#check @zipWithAddLoops.refines

/--
info: def Distillery.Kraken.zipWithAddLoops : BitVec 64 → Int64 → BlockM MachineData Unit :=
fun r₀ ra =>
  condState (fun st => CondCode.le.cmp (st.regs.rcx.toBitVec &&& st.regs.rcx.toBitVec) 0#64)
    (do
      modifyIf (fun s => stayIn r₀ s = true) id
      exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8#64) ra)
    do
    modifyIf (fun x => True) (setReg64 Reg64.rax fun st => 0#64)
    modifyIf (fun s => stayIn r₀ s = true) id
    { }.forIn PUnit.unit fun x x_1 => do
        modifyIf (loadOk 8 (sib 8 Reg64.rsi Reg64.rax 0))
            (loadReg 8 Reg64.r8 (sib 8 Reg64.rsi Reg64.rax 0) fun w x => w)
        modifyIf (loadOk 8 (sib 8 Reg64.rdi Reg64.rax 0))
            (loadReg 8 Reg64.r8 (sib 8 Reg64.rdi Reg64.rax 0) fun w st => w + st.regs.r8.toBitVec)
        modifyIf (storeOk 8 (sib 8 Reg64.rdx Reg64.rax 0))
            (storeWord 8 (sib 8 Reg64.rdx Reg64.rax 0) fun st => st.regs.r8.toBitVec)
        modifyIf (fun x => True) (setReg64 Reg64.rax fun st => st.regs.rax.toBitVec + 1#64)
        condState (fun st => CondCode.nz.cmp st.regs.rcx.toBitVec st.regs.rax.toBitVec)
            (do
              modifyIf (fun s => stayIn r₀ s = true) id
              pure (ForInStep.yield PUnit.unit))
            do
            modifyIf (fun s => stayIn r₀ s = true) id
            exitIf (retOk r₀ ra) (setReg64 Reg64.rsp fun x => r₀ + 8#64) ra
-/
#guard_msgs in
#print zipWithAddLoops

/-! ## 4. Registers as values, synthesized by `distill_def`

The state is the data memory alone, and the abstract program runs in `StateT DataMem Demonic`,
which has no exceptions. The lifting relation, the one hint of the run, is
`RegsRel [(.rdi, rdi), …, (.rax, rax)]`: it names the registers that become values. `rdi`, `rsi`,
`rdx`, `rcx` and `rsp` are parameters, and `rax` is the value of the loop. The loaded values of
`r8` become variables. `distill_def` synthesized `zipWithAddRegs₀`, and `sym_simp_def` states its
branch conditions as comparisons of the values in `zipWithAddRegs`. A jump is an `assert` that the
stack pointer lies in the frame. With `rsp` the stack pointer of the entry, these tests hold and
vanish. The return is an `assert` that the return slot at `rsp` holds the return address `ra`, and
it ends the abstract program: the exit relation relates the exit at `ra` with the stack pointer
`rsp + 8` to the return of `()`. Inside the loop, the return is a `break`: -/

/--
info: zipWithAddRegs.refines : ∀ (rdi rsi rdx rcx rsp : BitVec 64) (ra : Int64),
  ⦃ RegsRel [(Reg64.rdi, rdi), (Reg64.rsi, rsi), (Reg64.rdx, rdx), (Reg64.rcx, rcx), (Reg64.rsp, rsp)] ⦄
    (zipWithAddLoops rsp ra) ⪯[ofStateRepr MachineData.dmem] (zipWithAddRegs rdi rsi rdx rcx rsp ra) ⦃ fun x x_1 x_2 =>
    True; estack⟨fun l v t => l = ra ∧ t.regs.get64 Reg64.rsp = rsp + 8 ∧ v = ()⟩ ⦄
-/
#guard_msgs in
#check @zipWithAddRegs.refines

/--
info: def Distillery.Kraken.zipWithAddRegs : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic Unit :=
fun rdi rsi rdx rcx rsp ra =>
  if rcx.toInt ≤ 0 then assert fun m => retAddrAt m rsp = some ra
  else do
    let mut i := 0#64
    repeat'
      let x ← St.load 8 (rsi + i * 8#64)
      let x_1 ← St.load 8 (rdi + i * 8#64)
      St.store 8 (rdx + i * 8#64) (x_1 + x)
      if ¬rcx = i + 1#64 then 
        i := i + 1#64
      else
        assert fun m => retAddrAt m rsp = some ra
        break
-/
#guard_msgs in
#print zipWithAddRegs

/-! ## 5. The stack frame, synthesized by `distill_def`

The state splits the memory at the frame of the function into `frame` and `dmem`. The frame of
`zipWithAdd` is `Fr rsp 0 0`, the return slot alone. An address computed from the stack pointer goes
to `frame`; every other address goes to `dmem` and assumes that it misses the frame. The precondition
states the return address in the return slot, and the frame layer keeps that slot, so the
assertion of the return holds and vanishes: -/

/--
info: zipWithAddFrame.refines : ∀ (rdi rsi rdx rcx rsp sp : BitVec 64) (ra : Int64),
  ⦃ fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra ⦄
    (zipWithAddRegs₀ rdi rsi rdx rcx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))]
    (zipWithAddFrame rdi rsi rdx rcx rsp) ⦃ fun x x_1 x_2 => True; estack⟨⟩ ⦄
-/
#guard_msgs in
#check @zipWithAddFrame.refines

/--
info: def Distillery.Kraken.zipWithAddFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → StateT FState Demonic Unit :=
fun rdi rsi rdx rcx rsp =>
  St.condState (fun x => CondCode.le.cmp (rcx &&& rcx) 0#64) (pure PUnit.unit) do
    let _ ←
      { }.forIn 0#64 fun x i => do
          let x ← St.loadIn (Fr rsp 0 0) Region.dmem 8 (rsi + i * 8#64)
          let x_1 ← St.loadIn (Fr rsp 0 0) Region.dmem 8 (rdi + i * 8#64)
          St.storeIn (Fr rsp 0 0) Region.dmem 8 (rdx + i * 8#64) (x_1 + x)
          St.condState (fun x => CondCode.nz.cmp rcx (i + 1#64)) (pure (ForInStep.yield (i + 1#64)))
              (pure (ForInStep.done i))
    pure PUnit.unit
-/
#guard_msgs in
#print zipWithAddFrame

/-! ## 6. Arrays, synthesized by `distill_def`

The state is the output array. The input arrays are parameters, named by their base addresses, and
the loads and the store become array reads and an array update. The words that count become
numbers: the loop word `v` of `zipWithAddFrame` holds the number `i` (`v ≐ₙ i`), the length `rcx`
holds `n`, and the comparisons of the words become comparisons of the numbers. The relation of the
loop, the hint of the run, states `v ≐ₙ i`, the bound `i < n`, the layout
`ArrayLayout 8 64 [(A, a), (B, b)] O n` of `dmem`, and `ZipApart`: each array misses the frame,
which discharges the assumption of each access. `distill_def` synthesized `zipWithAddArrays₀`, and
`sym_simp_def` puts the array reads in place and states the conditions as propositions in
`zipWithAddArrays`: -/

/--
info: zipWithAddArrays.refines : ∀ (A B O r₀ : BitVec 64) (n : Nat) (a b : Array (BitVec 64)),
  ⦃ fun s =>
    A ≐ₐ a ∧
      B ≐ₐ b ∧ a.size = n ∧ b.size = n ∧ ArrayLayout 8 64 [(A, a), (B, b)] O n s.dmem ∧ ZipApart (Fr r₀ 0 0) A B O n ⦄
    (zipWithAddFrame A B O (BitVec.ofNat 64 n) r₀) ⪯[ofStateRepr fun s => outView 8 64 O n s.dmem]
    (zipWithAddArrays n a b) ⦃ fun x x_1 x_2 => True; estack⟨⟩ ⦄
-/
#guard_msgs in
#check @zipWithAddArrays.refines

/--
info: def Distillery.Kraken.zipWithAddArrays : Nat →
  Array (BitVec 64) → Array (BitVec 64) → StateT (Array (BitVec 64)) Demonic Unit :=
fun n a b =>
  if n = 0 then pure PUnit.unit
  else do
    let mut i := 0
    repeat'
      modify fun o => o.set! i (a[i]! + b[i]!)
      if ¬n = i + 1 then 
        i := i + 1
      else
        break
-/
#guard_msgs in
#print zipWithAddArrays

/-! ## 7. The program without state

`distill_def` relates the array program to a program in `Demonic` under `Concretization.dropState`,
one operation at a time. The output array becomes a value: the program starts from the initial output
array `o`, its loop has the mutable variables `i` for the index and `o` for the array, and it returns
the final array: -/

/--
info: def Distillery.Kraken.zipWithAddPure : Nat →
  Array (BitVec 64) → Array (BitVec 64) → Array (BitVec 64) → Demonic (Array (BitVec 64)) :=
fun n a b o =>
  if n = 0 then pure o
  else do
    let mut i := 0
    let mut o := o
    repeat'
      o := o.set! i (a[i]! + b[i]!)
      if ¬n = i + 1 then 
        i := i + 1
      else
        break
    pure o
-/
#guard_msgs in
#print zipWithAddPure

/-! `vcgen` proves that the program returns `Array.zipWith (· + ·)` of its inputs, from a loop
invariant and a measure: -/

/--
info: @zipWithAddPure_spec : ∀ {n : Nat} {a b o : Array (BitVec 64)},
  a.size = n →
    b.size = n → o.size = n → ⦃ True ⦄ zipWithAddPure n a b o ⦃ fun r => r = Array.zipWith (fun x1 x2 => x1 + x2) a b ⦄
-/
#guard_msgs in
#check @zipWithAddPure_spec

/-! ## 8. Back to the machine code

`Refinement.comp_le` composes the refinements of the layers into one refinement from the x64 text to
the program without state: -/

#check @zipWithAdd_refines_Pure

/-! One `Refinement.transport` of this refinement and of `zipWithAddPure_spec`, and the reading of
the output array as memory words, give the result on the machine code: -/

/--
info: @zipWithAdd_correct : ∀ [inst : Host] [inst_1 : FunDecls] [Embeds zipWithAdd] (s : MachineData) (ra : Int64)
  {A B O : BitVec 64} {n : Nat},
  (s.push64 ra).regs.get64 Reg64.rdi = A →
    (s.push64 ra).regs.get64 Reg64.rsi = B →
      (s.push64 ra).regs.get64 Reg64.rdx = O →
        (s.push64 ra).regs.get64 Reg64.rcx = BitVec.ofNat 64 n →
          ZipArrays (s.push64 ra).dmem A B O ((s.push64 ra).regs.get64 Reg64.rsp) n →
            ⦃ fun t => t = s.push64 ra ⦄ zipWithAdd ⦃ fun x x_1 => True; fun a t =>
              a = ra ∧
                t.regs.get64 Reg64.rsp = s.regs.get64 Reg64.rsp ∧
                  words 8 64 t.dmem O n =
                    List.zipWith (fun x1 x2 => x1 + x2) (words 8 64 (s.push64 ra).dmem A n)
                      (words 8 64 (s.push64 ra).dmem B n) ⦄
-/
#guard_msgs in
#check @zipWithAdd_correct
#print axioms zipWithAdd_correct

/-! ## 9. Bonus: the bytes

`zipWithAddBinary` is a plain `ByteArray`: the 28 bytes of machine code that the assembler emits for
the text. The loader maps every binary at `Binary.base`. The semantics of a binary fetches and
decodes one instruction at the program counter and runs kraken's semantics of that instruction.
`Binary.Assembles zipWithAdd zipWithAddBinary` states that the host lays out the text from
`Binary.base` and that the bytes at every address decode to the instruction of the text there. Under
that hypothesis the binary refines the text: -/

#check @Binary.refines_program
#check @zipWithAddBinary_refines_zipWithAdd

/-! Composed with the chain of refinements, the result holds for the bytes of every host that
assembles the text to them: -/

#check @zipWithAddBinary_correct

/-! `Binary.check` walks the text, the sizes and the bytes in one pass. One evaluation of it builds
the host `zipWithAddHost` and proves that it assembles the text to the bytes, which gives the
statement without a host: -/

#check @Binary.assembles_of_check
#check zipWithAddBinary_check
#check @zipWithAddHost_assembles
#check @zipWithAddHost_correct
#print axioms zipWithAddHost_correct

/-! ## 10. A second program: `memmove`

The same layers refine clang's `memmove` of `n` bytes, with the same rules. The text copies backward
when the destination lies at or above the source, and forward otherwise. The register layer keeps
both loops, each with one loop word, and the return becomes the return of the abstract program. The
array layer assumes that the source and the destination do not overlap, names the direction test
`back`, and reads the source as the array `a`: -/

/--
info: def Distillery.Kraken.memmoveArrays : Nat → Array (BitVec 8) → Bool → StateT (Array (BitVec 8)) Demonic Unit :=
fun n a back =>
  if back = true then
    if n = 0 then pure PUnit.unit
    else do
      let mut i := n
      repeat'
        modify fun o => o.set! (i - 1) a[i - 1]!
        if ¬i - 1 = 0 then 
          i := i - 1
        else
          break
  else
    if n = 0 then pure PUnit.unit
    else do
      let mut i := 0
      repeat'
        modify fun o => o.set! i a[i]!
        if ¬n = i + 1 then 
          i := i + 1
        else
          break
-/
#guard_msgs in
#print memmoveArrays

/-! `distill_def` relates the array program to a program without state. Each loop has the mutable
variables `i` and `o`: -/

/--
info: def Distillery.Kraken.memmovePure : Nat → Array (BitVec 8) → Bool → Array (BitVec 8) → Demonic (Array (BitVec 8)) :=
fun n a back o =>
  if back = true then
    if n = 0 then pure o
    else do
      let mut i := n
      let mut o := o
      repeat'
        o := o.set! (i - 1) a[i - 1]!
        if ¬i - 1 = 0 then 
          i := i - 1
        else
          break
      pure o
  else
    if n = 0 then pure o
    else do
      let mut i := 0
      let mut o := o
      repeat'
        o := o.set! i a[i]!
        if ¬n = i + 1 then 
          i := i + 1
        else
          break
      pure o
-/
#guard_msgs in
#print memmovePure

/-! `vcgen` proves that both loops return the source array `a`: -/

#check @memmovePure_spec

/-! The composition and one transport give the result for the x64 text: -/

#check @memmove_correct
#print axioms memmove_correct

/-! ## 11. A third program: binary search

`bsearch` searches `n` signed words at `rdi` for `rdx` and returns an index or `-1` in `rax`. Its
loop runs through several blocks, and `cfgLoop_header` makes the loop header `LBB0_3` a `repeat'`. The
register layer uses the same rules as for `zipWithAdd` and `memmove`. A byte register `r9b` tells
the copies of the block `LBB0_2` whether to continue. Each test of `r9b` reads a constant that the
register layer knows, and the simplification of `bsearchRegs₀` folds the test and removes the branch
that the test excludes. The exit
relation relates the return at `ra` to the return of the value of `rax`, so the loop value holds the
bounds and the result register, and the program returns the result after the loop: -/

/--
info: def Distillery.Kraken.bsearchRegs : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → StateT DataMem Demonic (BitVec 64) :=
fun rdi rsi rdx rax rsp ra => do
  let mut a := (0#64, rsi, rax)
  repeat'
    if a.snd.fst ≤ a.fst then 
      assert fun m => retAddrAt m rsp = some ra
      a := (a.fst, a.snd.fst, 18446744073709551615#64)
      break
    else
      let x ← St.load 8 (rdi + (a.fst + (a.snd.fst - a.fst).ushiftRight 1) * 8#64)
      if x.toInt < rdx.toInt then 
        a := (a.fst + (a.snd.fst - a.fst).ushiftRight 1 + 1#64, a.snd.fst, a.snd.snd)
      else
        if x.toInt ≤ rdx.toInt then 
          assert fun m => retAddrAt m rsp = some ra
          a := (a.fst, a.snd.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1)
          break
        else
          a := (a.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1, a.snd.snd)
  pure a.snd.snd
-/
#guard_msgs in
#print bsearchRegs

/-! Over the array of words, the bounds are numbers `lo ≤ hi ≤ n`, and the result is an optional
index, `none` until the loop leaves: -/

/--
info: def Distillery.Kraken.bsearchArrays : BitVec 64 → Nat → Array (BitVec 64) → StateT Unit Demonic (Option Nat) :=
fun key n a => do
  let mut a_1 := (0, n, none)
  repeat'
    if a_1.snd.fst ≤ a_1.fst then 
      a_1 := (a_1.fst, a_1.snd.fst, none)
      break
    else
      if a[a_1.fst + (a_1.snd.fst - a_1.fst) / 2]!.toInt < key.toInt then 
        a_1 := (a_1.fst + (a_1.snd.fst - a_1.fst) / 2 + 1, a_1.snd.fst, a_1.snd.snd)
      else
        if a[a_1.fst + (a_1.snd.fst - a_1.fst) / 2]!.toInt ≤ key.toInt then 
          a_1 := (a_1.fst, a_1.snd.fst, some (a_1.fst + (a_1.snd.fst - a_1.fst) / 2))
          break
        else
          a_1 := (a_1.fst, a_1.fst + (a_1.snd.fst - a_1.fst) / 2, a_1.snd.snd)
  pure a_1.snd.snd
-/
#guard_msgs in
#print bsearchArrays

/-! `distill_def` relates the array program to a program without state, with the loop value
`(lo, hi, res)`: -/

/--
info: def Distillery.Kraken.bsearchPure : BitVec 64 → Nat → Array (BitVec 64) → Demonic (Option Nat) :=
fun key n a => do
  let mut a_1 := (0, n, none)
  repeat'
    have i : Nat × Nat × Option Nat := (a_1.fst, a_1.snd.fst, a_1.snd.snd)
    have o : PUnit := PUnit.unit
    if i.snd.fst ≤ i.fst then 
      a_1 := (i.fst, i.snd.fst, none)
      break
    else
      if a[i.fst + (i.snd.fst - i.fst) / 2]!.toInt < key.toInt then 
        a_1 := (i.fst + (i.snd.fst - i.fst) / 2 + 1, i.snd.fst, i.snd.snd)
      else
        if a[i.fst + (i.snd.fst - i.fst) / 2]!.toInt ≤ key.toInt then 
          a_1 := (i.fst, i.snd.fst, some (i.fst + (i.snd.fst - i.fst) / 2))
          break
        else
          a_1 := (i.fst, i.fst + (i.snd.fst - i.fst) / 2, i.snd.snd)
  have i : Nat × Nat × Option Nat := (a_1.fst, a_1.snd.fst, a_1.snd.snd)
  have o : PUnit := PUnit.unit
  pure i.snd.snd
-/
#guard_msgs in
#print bsearchPure

/-! `vcgen` proves that the program returns an index of `key`, or `none` when the sorted array does
not hold `key`. The composition and one transport give the result for the x64 text: -/

#check @bsearchPure_spec
#check @bsearch_correct
#print axioms bsearch_correct

end Distillery.Kraken.Walkthrough
