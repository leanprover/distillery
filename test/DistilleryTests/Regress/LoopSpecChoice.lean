import DistilleryTests.Setup.Blocks
import Distillery.RefSpec.Loop
import Distillery.FixLoop.Delab

/-!
# The choice between the loop specs

The concrete program and the exception stacks determine the spec of a loop. The programs combine a
`return` in the loop (`B`, `C`, `N`), a `throw` in the loop (`B`, `D`, `N`), and code after the loop
(all except `F`). `N` returns out of a nested loop. The abstract programs `Ab` to `Nb` have the exception
layer of the concrete program. `Aa` to `Na` have no exception layer.
-/

open Std.WP Lean.Order Distillery Distillery.Blocks
open Distillery.Concretization (ofStateRepr)

namespace Distillery.Blocks.LoopSpecChoice

attribute [local distill_pure low] PureRefinement.refl

@[local distill_pure] distill_congr abs_eq (· = · : Nat → Nat → Prop)

@[local distill_pure] distill_congr abs_add (· + · : Nat → Nat → Nat)

@[local distill_pure] distill_congr abs_lt (· < · : Nat → Nat → Prop)

/-! ## One exception layer -/

noncomputable def A (n : Nat) : BlockM CS Nat := do
  let r ← forIn FixLoop.mk 0 (fun _ c => if c = n then pure (.done c) else pure (.yield (c + 1)))
  pure (r + 1)

noncomputable def F (n : Nat) : BlockM CS Nat :=
  forIn FixLoop.mk 0 (fun _ c => if c = n then pure (.done c) else pure (.yield (c + 1)))

noncomputable def B (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  repeat'
    if i = n then return i
    if n < i then throw .exit
    i := i + 1
  return n

noncomputable def C (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  while' i < n do
    if i = 5 then return i
    i := i + 1
  return n

noncomputable def D (n : Nat) : BlockM CS Nat := do
  let r ← forIn FixLoop.mk 0 (fun _ c =>
    if c = n then pure (.done c) else if n < c then throw .exit else pure (.yield (c + 1)))
  pure (r + 1)

macro "tst " nm:ident p:ident : command => do
  let l ← `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(distill_def $nm (n : Nat) : StateT (BitVec 64) Demonic Nat from
      ⦃(⊤ : CS → Prop)⦄ ($p n) ⪯[ofStateRepr view] $nm
        ⦃fun c a _ => PureRefinement c a True Eq; (fun l av _ => l = .exit ∧ av = 0, estack⟨⟩)⦄
      using [$l]
      invariants
      · fun _ c a _ => PureRefinement c a True Eq
      with finish)

macro "tst' " nm:ident p:ident : command => do
  let l ← `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(distill_def $nm (n : Nat) : BlockM (BitVec 64) Nat from
      ⦃(⊤ : CS → Prop)⦄ ($p n) ⪯[ofStateRepr view] $nm
        ⦃fun c a _ => PureRefinement c a True Eq; (fun l l' _ => l = l', estack⟨⟩)⦄
      using [$l]
      invariants
      · fun _ c a _ => PureRefinement c a True Eq
      with finish)

tst Aa A
tst' Ab A
tst Fa F
tst' Fb F
tst Ba B
tst' Bb B
tst Ca C
tst' Cb C
tst Da D
tst' Db D

/--
info: def Distillery.Blocks.LoopSpecChoice.Da : Nat → StateT (BitVec 64) Demonic Nat :=
fun n => do
  let mut c := 0
  repeat'
    if c = n then 
      break
    else
      if n < c then 
        return 0
      else
        c := c + 1
  pure (c + 1)
-/
#guard_msgs in
#print Da

/--
info: def Distillery.Blocks.LoopSpecChoice.Ba : Nat → StateT (BitVec 64) Demonic Nat :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x a =>
        if a.snd = n then pure (ForInStep.done (some a.snd, a.snd))
        else
          have __do_jp := fun x =>
            have i := a.snd + 1;
            pure (ForInStep.yield (none, i));
          if n < a.snd then pure (ForInStep.done (some 0, a.snd)) else __do_jp PUnit.unit
  match r.fst with
    | some a => pure a
    | none => pure n
-/
#guard_msgs in
#print Ba

/-! ## A return out of a nested loop -/

noncomputable def N (n : Nat) : BlockM CS Nat := do
  let mut i := 0
  repeat'
    let mut j := 0
    repeat'
      if j = n then return i
      if i < j then break
      if n < j then throw .exit
      j := j + 1
    i := i + 1
  return n

macro "tstN " nm:ident t:term ";" e:term : command => `(
  distill_def $nm (n : Nat) : $t from
      ⦃(⊤ : CS → Prop)⦄ (N n) ⪯[ofStateRepr view] $nm
        ⦃fun c a _ => PureRefinement c a True Eq; $e⦄
      using [N]
      invariants
      · fun _ c a _ => PureRefinement c a True Eq
      · fun _ c a _ => PureRefinement c a True Eq
      with finish)

tstN Na StateT (BitVec 64) Demonic Nat ;
  (fun l av _ => l = .exit ∧ av = 0, estack⟨⟩)
tstN Nb BlockM (BitVec 64) Nat ;
  (fun l l' _ => l = l', estack⟨⟩)

/--
info: def Distillery.Blocks.LoopSpecChoice.Na : Nat → StateT (BitVec 64) Demonic Nat :=
fun n => do
  let r ←
    forIn { } (none, 0) fun x a => do
        let r ←
          forIn { } (none, 0) fun x a_1 =>
              if a_1.snd = n then pure (ForInStep.done (some (ForInStep.done (some a.snd, a.snd)), a_1.snd))
              else
                if a.snd < a_1.snd then pure (ForInStep.done (none, a_1.snd))
                else
                  have __do_jp := fun x =>
                    have j := a_1.snd + 1;
                    pure (ForInStep.yield (none, j));
                  if n < a_1.snd then pure (ForInStep.done (some (ForInStep.done (some 0, a.snd)), a_1.snd))
                  else __do_jp PUnit.unit
        match r.fst with
          | some a => pure a
          | none =>
            have i := a.snd + 1;
            pure (ForInStep.yield (none, i))
  match r.fst with
    | some a => pure a
    | none => pure n
-/
#guard_msgs in
#print Na

end Distillery.Blocks.LoopSpecChoice
