import Demo.Memmove.Regs
import Demo.Frame

/-!
# `memmove` with its frame split off

`memmoveFrame₀` is `memmoveRegs₀` over the split state `FState`, synthesized by `distill`, for the
frame `Fr rsp 0 0` of the return slot alone. Every access goes to `dmem` and assumes that it misses
the frame. `memmoveFrame` takes `rsp` for `sp`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken

synth_def memmoveFrame₀ (rdi rsi rdx rsp sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (memmoveRegs₀ rdi rsi rdx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))] memmoveFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [memmoveRegs₀, wrp_forIn_lockstep_bind_unit _ _ (_, _)]
  invariants
  · fun (v : BitVec 64 × BitVec 64) m (v' : BitVec 64 × BitVec 64) => match v, v' with
    | (c, d), (c', d') => c ≐ c' ∧ d ≐ d' ∧ retAddrAt m rsp = some ra
  · fun (v : BitVec 64 × BitVec 64) m (v' : BitVec 64 × BitVec 64) => match v, v' with
    | (c, d), (c', d') => c ≐ c' ∧ d ≐ d' ∧ retAddrAt m rsp = some ra
  with finish

synth_def memmoveFrame (rdi rsi rdx rsp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    memmoveFrame₀ rdi rsi rdx rsp ra = memmoveFrame
  by sym_simp_synth kraken [memmoveFrame₀]

/--
info: def Distillery.Kraken.memmoveFrame : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rdi rsi rdx rsp ra =>
  condState (fun x => CondCode.nc.cmp rdi rsi)
    (condState (fun x => CondCode.z.cmp (rdx &&& rdx) 0#64) (throw ra) do
      let _ ←
        { }.forIn (rdx, rdx) fun x a => do
            let x ← loadIn (Fr rsp 0 0) Region.dmem 1 (rsi + a.snd * 1#64 + BitVec.ofInt 64 (-1).toInt)
            storeIn (Fr rsp 0 0) Region.dmem 1 (rdi + a.snd * 1#64 + BitVec.ofInt 64 (-1).toInt) x
            condState (fun x => !a.fst - 1#64 == 0#64) (pure (ForInStep.yield (a.fst - 1#64, a.fst - 1#64))) (throw ra)
      pure PUnit.unit)
    (condState (fun x => CondCode.z.cmp (rdx &&& rdx) 0#64) (throw ra) do
      let _ ←
        { }.forIn (0#64, rdx) fun x a => do
            let x ← loadIn (Fr rsp 0 0) Region.dmem 1 (rsi + a.fst * 1#64)
            storeIn (Fr rsp 0 0) Region.dmem 1 (rdi + a.fst * 1#64) x
            condState (fun x => CondCode.nz.cmp a.snd (a.fst + 1#64)) (pure (ForInStep.yield (a.fst + 1#64, a.snd)))
                (throw ra)
      pure PUnit.unit)
-/
#guard_msgs in
#print memmoveFrame

theorem memmoveFrame.refines (rdi rsi rdx rsp sp : BitVec 64) (ra : Int64) :
    ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
      (memmoveRegs₀ rdi rsi rdx rsp rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 0 0))]
      (memmoveFrame rdi rsi rdx rsp ra)
      ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄ :=
  memmoveFrame.synth_spec rdi rsi rdx rsp ra ▸ memmoveFrame₀.synth_spec rdi rsi rdx rsp sp ra

#print memmoveFrame

end Distillery.Kraken
