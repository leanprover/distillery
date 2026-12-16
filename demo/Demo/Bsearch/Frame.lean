import Demo.Bsearch.Regs
import Demo.Frame

/-!
# The binary search with its frame split off

`bsearchFrame₀` is `bsearchRegs₀` over the split state `FState`, synthesized by `distill`, for the
frame `Fr rsp 0 0` of the return slot alone. Every access goes to `dmem` and assumes that it misses
the frame. `bsearchFrame` takes `rsp` for `sp`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

synth_def bsearchFrame₀ (rdi rsi rdx rax rsp sp : BitVec 64) (ra : Int64) : BlockM FState (BitVec 64) from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (bsearchRegs₀ rdi rsi rdx rax rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))] bsearchFrame₀
  ⦃fun v v' _ => v ≐ v'; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [bsearchRegs₀, wrp_forIn_lockstep_bind _ _ _ (_, _, _)]
  invariants
  · fun (v : BitVec 64 × BitVec 64 × BitVec 64) m (v' : BitVec 64 × BitVec 64 × BitVec 64) => match v, v' with
    | (c, d, r), (c', d', r') => c ≐ c' ∧ d ≐ d' ∧ r ≐ r' ∧ retAddrAt m rsp = some ra
  · fun (v : BitVec 64 × BitVec 64 × BitVec 64) _ (v' : BitVec 64 × BitVec 64 × BitVec 64) => match v, v' with
    | (c, d, r), (c', d', r') => c ≐ c' ∧ d ≐ d' ∧ r ≐ r'
  with finish

synth_def bsearchFrame (rdi rsi rdx rax rsp : BitVec 64) : BlockM FState (BitVec 64) from
    bsearchFrame₀ rdi rsi rdx rax rsp = bsearchFrame
  by sym_simp_synth kraken [bsearchFrame₀]

/--
info: def Distillery.Kraken.bsearchFrame : BitVec 64 →
  BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BlockM FState (BitVec 64) :=
fun rdi rsi rdx rax rsp => do
  let a ←
    { }.forIn (0#64, rsi, rax) fun x a =>
        condState (fun x => CondCode.be.cmp a.snd.fst a.fst)
          (pure (ForInStep.done (a.fst, a.snd.fst, 18446744073709551615#64))) do
          let x ← loadIn (Fr rsp 0 0) Region.dmem 8 (rdi + (a.fst + (a.snd.fst - a.fst).ushiftRight 1) * 8#64)
          condState (fun x_1 => CondCode.l.cmp x rdx)
              (pure (ForInStep.yield (a.fst + (a.snd.fst - a.fst).ushiftRight 1 + 1#64, a.snd.fst, a.snd.snd)))
              (condState (fun x_1 => CondCode.le.cmp x rdx)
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
      ⦃fun v v' _ => v ≐ v'; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  bsearchFrame.synth_spec rdi rsi rdx rax rsp ▸ bsearchFrame₀.synth_spec rdi rsi rdx rax rsp sp ra

#print bsearchFrame

end Distillery.Kraken
