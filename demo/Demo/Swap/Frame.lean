import Demo.Swap.Regs
import Demo.FrameCall

/-!
# `swap` with the frame of its caller split off

`swapFrame₀` is `swapRegs` over the split state `FState`, for any frame `bs`: `swap` has no frame of
its own, and its loads and stores go to `dmem`, at the abstract values `p` and `q` of the pointers
`rdi` and `rsi`. The precondition states the return address in the return slot, which lies in the
frame of the caller. `swapFrame₀.keepsFrame` states that `swap` leaves the frame unchanged, which
the call rule of a caller needs. The return of `swap` is the return of `swapFrame₀`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def swapFrame₀ (bs : List (BitVec 64 × Nat)) (rdi rsi rsp p q : BitVec 64) (ra : Int64) :
    StateT FState Demonic Unit from
  ⦃fun m => rdi ≐ p ∧ rsi ≐ q ∧ retAddrAt m rsp = some ra ∧ Mem.Blocks.Inside rsp 8 bs⦄
  (swapRegs rdi rsi rsp ra) ⪯[ofStateRepr (FState.split bs)] swapFrame₀
  ⦃fun _ _ _ => True; estack⟨⟩⦄
  using [swapRegs] with finish

/--
info: def Distillery.Kraken.swapFrame₀ : List (BitVec 64 × Nat) → BitVec 64 → BitVec 64 → StateT FState Demonic Unit :=
fun bs p q => do
  let x ← St.loadIn bs Region.dmem 8 p
  let x_1 ← St.loadIn bs Region.dmem 8 q
  St.storeIn bs Region.dmem 8 p x_1
  St.storeIn bs Region.dmem 8 q x
  pure PUnit.unit
-/
#guard_msgs in
#print swapFrame₀

theorem swapFrame₀.keepsFrame (bs : List (BitVec 64 × Nat)) (p q : BitVec 64) :
    KeepsFrame (swapFrame₀ bs p q) := by
  simp (maxDischargeDepth := 8) only [swapFrame₀, KeepsFrame.bind, KeepsFrame.loadIn_dmem,
    KeepsFrame.storeIn_dmem, KeepsFrame.pure, implies_true]

grind_pattern swapFrame₀.keepsFrame => KeepsFrame (swapFrame₀ bs p q)

end Distillery.Kraken
