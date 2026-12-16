import Demo.Frame
import Demo.Tests.StackFrame.Regs

/-!
# Stack frames split from the data memory

Regression tests for the frame layer on the leaf functions of `Demo.Tests.StackFrame.Regs`. Each `xF₀`
is `xL` over the split state `FState`, synthesized by `distill`, for the frame `Fr rsp 2 0` of two
reserved words and no stack arguments. The precondition marks `rsp` as the stack address `sp` and states
the return address in the return slot. The `#print` of each `xF` records the current result.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Kraken.Tests.StackFrame

synth_def pushPopFrame₀ [Host] [Embeds pushPop] (rbx r12 rsp : BitVec 64) (sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (pushPopRegs rbx r12 rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 2 0))] pushPopFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [pushPopRegs]
  with finish

#print pushPopFrame₀

synth_def localsFrame₀ [Host] [Embeds locals] (rdi rsi rsp : BitVec 64) (sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (localsRegs rdi rsi rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 2 0))] localsFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [localsRegs]
  with finish

#print localsFrame₀

synth_def bytesFrame₀ [Host] [Embeds bytes] (rax rsp : BitVec 64) (sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (bytesRegs rax rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 2 0))] bytesFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [bytesRegs]
  with finish

#print bytesFrame₀

synth_def halvesFrame₀ [Host] [Embeds halves] (rax rsp : BitVec 64) (sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (halvesRegs rax rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 2 0))] halvesFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [halvesRegs]
  with finish

#print halvesFrame₀

synth_def redZoneFrame₀ [Host] [Embeds redZone] (rdi rax rsp : BitVec 64) (sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
  ⦃fun m => rsp ≐ₛ sp ∧ retAddrAt m rsp = some ra⦄
  (redZoneRegs rdi rax rsp ra) ⪯[ofStateRepr (FState.split (Fr rsp 2 0))] redZoneFrame₀
  ⦃fun _ _ _ => True; (fun l l' _ => l = l', estack⟨⟩)⦄
  by distill [redZoneRegs]
  with finish

#print redZoneFrame₀

end Distillery.Kraken.Tests.StackFrame

/-! ## Forwarding

Each `xF` is `xF₀` with every load after a store at the same address replaced by the stored
value. -/

namespace Distillery.Kraken.Tests.StackFrame

synth_def pushPopFrame [Host] [Embeds pushPop] (rbx r12 sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    pushPopFrame₀ rbx r12 sp sp ra = pushPopFrame
  by sym_simp_synth kraken [pushPopFrame₀]

/--
info: def Distillery.Kraken.Tests.StackFrame.pushPopFrame : BitVec 64 → BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rbx r12 sp ra => do
  zoom Region.frame (store 8 (sp - 8#64) rbx)
  zoom Region.frame (store 8 (sp - 8#64 - 8#64) r12)
  throw ra
-/
#guard_msgs in
#print pushPopFrame

#print pushPopFrame

synth_def localsFrame [Host] [Embeds locals] (rdi rsi sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    localsFrame₀ rdi rsi sp sp ra = localsFrame
  by sym_simp_synth kraken [localsFrame₀]

/--
info: def Distillery.Kraken.Tests.StackFrame.localsFrame : BitVec 64 → BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rdi rsi sp ra => do
  zoom Region.frame (store 8 (sp - 16#64 + 8#64) rdi)
  zoom Region.frame (store 8 (sp - 16#64) rsi)
  throw ra
-/
#guard_msgs in
#print localsFrame

#print localsFrame

synth_def bytesFrame [Host] [Embeds bytes] (rax sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    bytesFrame₀ rax sp sp ra = bytesFrame
  by sym_simp_synth kraken [bytesFrame₀]

/--
info: def Distillery.Kraken.Tests.StackFrame.bytesFrame : BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rax sp ra => do
  zoom Region.frame (store 1 (sp - 16#64 + 3#64) rax)
  throw ra
-/
#guard_msgs in
#print bytesFrame

#print bytesFrame

synth_def halvesFrame [Host] [Embeds halves] (rax sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    halvesFrame₀ rax sp sp ra = halvesFrame
  by sym_simp_synth kraken [halvesFrame₀]

/--
info: def Distillery.Kraken.Tests.StackFrame.halvesFrame : BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rax sp ra => do
  zoom Region.frame (store 2 (sp - 8#64 - 2#64) rax)
  zoom Region.frame (store 2 (sp - 8#64 + 5#64) rax)
  throw ra
-/
#guard_msgs in
#print halvesFrame

#print halvesFrame

synth_def redZoneFrame [Host] [Embeds redZone] (rdi rax sp : BitVec 64) (ra : Int64) : BlockM FState Unit from
    redZoneFrame₀ rdi rax sp sp ra = redZoneFrame
  by sym_simp_synth kraken [redZoneFrame₀]

/--
info: def Distillery.Kraken.Tests.StackFrame.redZoneFrame : BitVec 64 → BitVec 64 → BitVec 64 → Int64 → BlockM FState Unit :=
fun rdi rax sp ra => do
  zoom Region.frame (store 8 (sp - 8#64) rdi)
  zoom Region.frame (store 1 (sp - 11#64) rax)
  throw ra
-/
#guard_msgs in
#print redZoneFrame

#print redZoneFrame

end Distillery.Kraken.Tests.StackFrame
