import Demo.Bsearch.Regs
import Demo.Frame

/-!
# The binary search with its frame split off

`bsearchFrame₀` is `bsearchRegs₀` over the split state `FState`, synthesized by `distill`, for the
frame `Fr rsp 0 0` of the return slot alone. Every access goes to `dmem` and assumes that it misses
the frame. The precondition marks `rsp` as the stack address `sp` and states the return address in
the return slot, so the assertions of the return hold and vanish. `bsearchFrame` takes `rsp` for
`sp`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

distill_def bsearchFrame₀ (rdi rsi rdx rax rsp sp : BitVec 64) (ra : Int64) :
    StateT FState Demonic (BitVec 64) from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (bsearchRegs₀ rdi rsi rdx rax rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))] bsearchFrame₀
  ⦃fun v v' _ => v ≐ v'; estack⟨⟩⦄
  using [bsearchRegs₀, St.RefSpec.forIn_lockstep_bind _ _ _ (_, _, _)]
  invariants
  · fun (v : BitVec 64 × BitVec 64 × BitVec 64) m (v' : BitVec 64 × BitVec 64 × BitVec 64) =>
      match v, v' with
      | (c, d, r), (c', d', r') => c ≐ c' ∧ d ≐ d' ∧ r ≐ r' ∧ retAddrAt m rsp = some ra
  · fun (v : BitVec 64 × BitVec 64 × BitVec 64) _ (v' : BitVec 64 × BitVec 64 × BitVec 64) =>
      match v, v' with
      | (c, d, r), (c', d', r') => c ≐ c' ∧ d ≐ d' ∧ r ≐ r'
  with finish

sym_simp_def bsearchFrame (rdi rsi rdx rax rsp : BitVec 64) : StateT FState Demonic (BitVec 64) from
    bsearchFrame₀ rdi rsi rdx rax rsp
  using kraken [bsearchFrame₀, St.condState_true, St.condState_false, BitVec.take_eq_setWidth]

/--
info: def Distillery.Kraken.bsearchFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → StateT FState Demonic (BitVec 64) :=
fun rdi rsi rdx rax rsp => do
  let a ←
    forIn { } (0#64, rsi, rax) fun x a =>
        St.condState (fun x => CondCode.be.cmp a.snd.fst a.fst)
          (pure (ForInStep.done (a.fst, a.snd.fst, 18446744073709551615#64))) do
          let x ← St.loadIn (Fr rsp 0 0) Region.dmem 8 (rdi + (a.fst + (a.snd.fst - a.fst).ushiftRight 1) * 8#64)
          St.condState (fun x_1 => CondCode.l.cmp x rdx)
              (pure (ForInStep.yield (a.fst + (a.snd.fst - a.fst).ushiftRight 1 + 1#64, a.snd.fst, a.snd.snd)))
              (St.condState (fun x_1 => CondCode.le.cmp x rdx)
                (pure (ForInStep.done (a.fst, a.snd.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1)))
                (pure (ForInStep.yield (a.fst, a.fst + (a.snd.fst - a.fst).ushiftRight 1, a.snd.snd))))
  pure a.snd.snd
-/
#guard_msgs in
#print bsearchFrame

theorem bsearchFrame.refines (rdi rsi rdx rax rsp sp : BitVec 64) (ra : Int64) :
    ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
      (bsearchRegs₀ rdi rsi rdx rax rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))]
      (bsearchFrame rdi rsi rdx rax rsp)
      ⦃fun v v' _ => v ≐ v'; estack⟨⟩⦄ :=
  bsearchFrame.synth_spec rdi rsi rdx rax rsp ▸ bsearchFrame₀.synth_spec rdi rsi rdx rax rsp sp ra

end Distillery.Kraken
