import Demo.Reverse.Frame
import Demo.ArraysFrame

/-!
# `reverse_` over an array

`reverseArrays₀` is `reverseFrame` over the array of `n` words at `rdi`, synthesized by `distill`, and
`reverseArrays` is `reverseArrays₀` with the reads and writes of one step merged into one `modify`.
The array is read and written in place: a load reads the abstract state, and the pointers of the
loop become indices into it (`Index`). The loop has one variable `i`, the index of the lower
pointer: the upper pointer is at index `n - 1 - i`. The accesses to the frame leave the array
unchanged and vanish. The precondition states the layout `ArrayLayout 8 64 [] rdi n` of `dmem`,
that the array is apart from the frame, and that the frame is mapped.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)
open scoped Distillery.Kraken.WordNat

namespace Distillery.Kraken

distill_def reverseArrays₀ [Host] [Embeds swap] (rdi rsi rax rbx r12 r14 r15 rsp : BitVec 64) (n : Nat) :
    StateT (Array (BitVec 64)) Demonic Unit from
  ⦃fun s => rsi ≐ₙ n ∧ ArrayLayout 8 64 [] rdi n s.dmem ∧
    Mem.Blocks.Disjoint [(rdi, 8 * n)] (Fr rsp 6 0) ∧ Mem.Mapped (Fr rsp 6 0) s.frame⦄
  (reverseFrame rdi rsi rax rbx r12 r14 r15 rsp) ⪯[ofStateRepr fun s : FState => outView 8 64 rdi n s.dmem]
    reverseArrays₀
  ⦃fun _ _ _ => True; estack⟨⟩⦄
  using [reverseFrame, St.RefSpec.forIn_lockstep_bind_unit _ _ _]
  invariants
  · fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (s : FState) (pi : Nat) =>
      match v with
      | (p, q, k, i) =>
        PureRefinement p pi True (Index 8 rdi) ∧ PureRefinement q (n - 1 - pi) True (Index 8 rdi) ∧
        k ≐ₙ (n - 1 - pi) ∧ i ≐ₙ (pi + 1) ∧ pi < n - 1 - pi ∧
        ArrayLayout 8 64 [] rdi n s.dmem ∧ Mem.Blocks.Disjoint [(rdi, 8 * n)] (Fr rsp 6 0) ∧
        Mem.Mapped (Fr rsp 6 0) s.frame
  with finish

sym_simp_def reverseArrays (n : Nat) : StateT (Array (BitVec 64)) Demonic Unit from reverseArrays₀ n
  using kraken [reverseArrays₀, bind_assoc, Nat.zero_add, St.condState_const, St.get_bind_get,
    St.modify_bind_modify, St.get_bind_modify, Prod.eta]

/--
info: def Distillery.Kraken.reverseArrays : Nat → StateT (Array (BitVec 64)) Demonic Unit :=
fun n =>
  if n.blt 2 = true then pure PUnit.unit
  else do
    let mut i := 0
    repeat'
      modify fun o => (o.set! i o[n - 1 - i]!).set! (n - 1 - i) o[i]!
      if (i + 1).blt (n - 1 - i - 1) = true then 
        i := i + 1
      else
        break
-/
#guard_msgs in
#print reverseArrays

theorem reverseArrays.refines [Host] [Embeds swap] (rdi rsi rax rbx r12 r14 r15 rsp : BitVec 64) (n : Nat) :
    ⦃fun s => rsi ≐ₙ n ∧ ArrayLayout 8 64 [] rdi n s.dmem ∧ Mem.Blocks.Disjoint [(rdi, 8 * n)] (Fr rsp 6 0) ∧
      Mem.Mapped (Fr rsp 6 0) s.frame⦄
      (reverseFrame rdi rsi rax rbx r12 r14 r15 rsp) ⪯[ofStateRepr fun s : FState => outView 8 64 rdi n s.dmem]
      (reverseArrays n) ⦃fun _ _ _ => True; estack⟨⟩⦄ :=
  reverseArrays.synth_spec n ▸ reverseArrays₀.synth_spec rdi rsi rax rbx r12 r14 r15 rsp n

end Distillery.Kraken
