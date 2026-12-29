import Demo.Bsearch.Regs
import Demo.Frame

/-!
# The binary search with its frame split off

`bsearchFrame₀` is `bsearchRegs₀` over the split state `FState`, synthesized by `distill`, for the
frame `Fr rsp 0 0` of the return slot alone. Every access goes to `dmem` and assumes that it misses
the frame. The precondition marks `rsp` as the stack address `sp`. The concretization has the
invariant that the return slot holds the return address, so the assertions of the return hold and
vanish. `bsearchFrame` takes `rsp` for `sp`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Distillery.WithInv

namespace Distillery.Kraken

distill_def bsearchFrame₀ (rdi rsi rdx rax rsp sp : BitVec 64) (ra : Int64) :
    StateT FState Demonic (BitVec 64) from
  ⦃fun _ => rsp ≐ₛ sp⦄
  (bsearchRegs₀ rdi rsi rdx rax rsp rsp ra)
    ⪯[ofStateRepr (FState.split (Fr rsp 0 0)) |>.withInv fun m => retAddrAt m rsp = some ra] bsearchFrame₀
  ⦃fun v v' _ => v ≐ v'; estack⟨⟩⦄
  using [bsearchRegs₀] with finish

sym_simp_def bsearchFrame (rdi rsi rdx rax rsp : BitVec 64) : StateT FState Demonic (BitVec 64) from
    bsearchFrame₀ rdi rsi rdx rax rsp
  using kraken [bsearchFrame₀, BitVec.take_eq_setWidth]

/--
info: def Distillery.Kraken.bsearchFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → StateT FState Demonic (BitVec 64) :=
fun rdi rsi rdx rax rsp => do
  let mut a := (0#64, rsi, rax)
  repeat'
    if CondCode.be.cmp a.snd.fst a.fst = true then 
      a := (a.fst, a.snd.fst, 18446744073709551615#64)
      break
    else
      let x ← St.loadIn (Fr rsp 0 0) Region.dmem 8 (rdi + (a.fst + (a.snd.fst - a.fst).ushiftRight 1) * 8#64)
      if CondCode.l.cmp x rdx = true then 
        a := (a.fst + (a.snd.fst - a.fst).ushiftRight 1 + 1#64, a.snd.fst, a.snd.snd)
      else
        if CondCode.le.cmp x rdx = true then 
          a := (a.fst, a.snd.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1)
          break
        else
          a := (a.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1, a.snd.snd)
  pure a.snd.snd
-/
#guard_msgs in
#print bsearchFrame

theorem bsearchFrame.refines (rdi rsi rdx rax rsp sp : BitVec 64) (ra : Int64) :
    ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
      (bsearchRegs₀ rdi rsi rdx rax rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))]
      (bsearchFrame rdi rsi rdx rax rsp)
      ⦃fun v v' _ => v ≐ v'; estack⟨⟩⦄ :=
  bsearchFrame.synth_spec rdi rsi rdx rax rsp ▸ Refinement.of_withInv (bsearchFrame₀.synth_spec rdi rsi rdx rax rsp sp ra)

end Distillery.Kraken
