import Demo.BlockLoop
import Distillery.Tactic.Distill.Command

/-!
# The block loop and its structuring equations

`cfgLoop_header` makes a label the header of a loop over the other blocks: `loopAB` is a
two-block loop, and `twoBack` a header with two back edges. Structuring applies `cfgLoop_header`
at every label and pushes the headers' handlers to the literal throws: `chain` is a chain of jumps
that evaluates to its last jump, `cycle` a two-block cycle that keeps one `repeat'` loop, and
`nested` an outer header whose handler crosses an inner loop by `BlockLoop.tryCatch_forIn_bind`. These blocks
run with the test `stay` that always holds.

In `ret` the state is a stack pointer and the loop stays while it is `0`. Block `1` sets the stack
pointer to `1` and jumps to the address `0`, which has a block: the loop leaves at `0` all the same.
-/

set_option sym.debug true

open Std.WP Lean.Order Distillery Distillery.Kraken

namespace Distillery.BlockLoopTest

open BlockLoop

abbrev M := ExceptT Nat (StateT Bool Demonic)

def loopAB : Nat → Option (M Unit) :=
  fun l => if l = 0 then some (throw 1) else if l = 1 then some (throw 0) else none

example : cfgLoop (fun _ => true) loopAB 0 = condState (fun _ => true) (forIn FixLoop.mk PUnit.unit (fun _ _ =>
    tryCatch (tryCatch (throw 1) (cfgLoop (fun _ => true) (fun j => if j = 0 then none else loopAB j))
        >>= fun _ => pure (ForInStep.done PUnit.unit))
      (fun l' => if l' = 0 then condState (fun _ => true) (pure (ForInStep.yield PUnit.unit)) (throw l')
        else throw l'))) (throw 0) :=
  cfgLoop_header_of_some _ loopAB rfl

def header : M Unit := get >>= fun b => if b then throw 1 else throw 2

def twoBack : Nat → Option (M Unit) :=
  fun l => if l = 0 then some header else if l = 1 then some (throw 0)
    else if l = 2 then some (throw 0) else none

example : cfgLoop (fun _ => true) twoBack 0 = condState (fun _ => true) (forIn FixLoop.mk PUnit.unit (fun _ _ =>
    tryCatch (tryCatch header (cfgLoop (fun _ => true) (fun j => if j = 0 then none else twoBack j))
        >>= fun _ => pure (ForInStep.done PUnit.unit))
      (fun l' => if l' = 0 then condState (fun _ => true) (pure (ForInStep.yield PUnit.unit)) (throw l')
        else throw l'))) (throw 0) :=
  cfgLoop_header_of_some _ twoBack rfl

-- The `Sym.simp` variant of the structuring steps on `M`.
register_sym_simp blockLoopM where
  pre := beta >> proj >> reduce_control >> rewrite block_loop_sym_simp with self
  post := ground >> ctor_eq >> rewrite sym_simp >> rewrite [Option.isSome_some, Option.isSome_none,
    Option.getD_some, cfgLoop_header, cfgLoop_eq_throw, ExceptT.bind_throw, FixLoop.forIn_throw,
    FixLoop.forIn_bind_done, bind_pure_unit, ThrowsOnly.pure, ThrowsOnly.throw, ThrowsOnly.bind, ThrowsOnly.forIn, ThrowsOnly.tryCatch, ThrowsOnly.condState,
    condState_true, ne_eq, not_false_eq_true, implies_true, forall_const, or_true, true_or] with self
  discharger := self
  maxDischargeDepth := 64

def chain : Nat → Option (M Unit) :=
  fun l => if l = 0 then some (throw 1) else if l = 1 then some (throw 2)
    else if l = 2 then some (throw 7) else none

sym_simp_def chainS : M Unit from cfgLoop (fun _ => true) chain 0
  using blockLoopM [chain]

/-- info: def Distillery.BlockLoopTest.chainS : M Unit :=
throw 7 -/
#guard_msgs in
#print chainS

def cycle : Nat → Option (M Unit) :=
  fun l => if l = 0 then some (throw 1) else if l = 1 then some (throw 0) else none

sym_simp_def cycleS : M Unit from cfgLoop (fun _ => true) cycle 0
  using blockLoopM [cycle]

/-- info: def Distillery.BlockLoopTest.cycleS : M Unit :=
forIn { } PUnit.unit fun x x_1 => pure (ForInStep.yield PUnit.unit) -/
#guard_msgs in
#print cycleS

/-! The inner header `1` loops forever, and the handler of the outer header `0` crosses it: the
inner loop never throws `0`. -/

def nested : Nat → Option (M Unit) :=
  fun l => if l = 0 then some (throw 1) else if l = 1 then some (throw 1) else none

sym_simp_def nestedS : M Unit from cfgLoop (fun _ => true) nested 0
  using blockLoopM [nested]

/-- info: def Distillery.BlockLoopTest.nestedS : M Unit :=
forIn { } PUnit.unit fun x x_1 => pure (ForInStep.yield PUnit.unit) -/
#guard_msgs in
#print nestedS

abbrev N := ExceptT Nat (StateT Nat Demonic)

theorem tryCatch_set_bind {β : Type} (t : Nat) (k : PUnit → N β) (h : Nat → N β) :
    tryCatch (set t >>= k) h = set t >>= fun u => tryCatch (k u) h := rfl

theorem set_bind_condState {β : Type} (t : Nat) (c : Nat → Bool) (x y : N β) :
    (set t >>= fun _ => condState c x y) = (set t >>= fun _ => if c t then x else y) := rfl

-- The `Sym.simp` variant of the structuring steps on `N`.
register_sym_simp blockLoopN where
  pre := beta >> proj >> reduce_control >>
    rewrite block_loop_sym_simp with self >>
    rewrite [tryCatch_set_bind, condState_bind, set_bind_condState] with self
  post := ground >> ctor_eq >> rewrite sym_simp >>
    rewrite [Option.isSome_some, Option.isSome_none, Option.getD_some, cfgLoop_header, cfgLoop_eq_throw,
      ExceptT.bind_throw, bind_assoc, FixLoop.forIn_bind_throw, FixLoop.forIn_throw, condState_condState_left,
      condState_condState_right, Nat.reduceBEq, Nat.reduceEqDiff, Bool.false_eq_true, ite_false,
      ite_true, reduceIte] with self
  discharger := self
  maxDischargeDepth := 64

def ret : Nat → Option (N Unit) :=
  fun l => if l = 0 then some (throw 1) else if l = 1 then some (set 1 >>= fun _ => throw 0) else none

sym_simp_def retS : N Unit from cfgLoop (· == 0) ret 0 using blockLoopN [ret]

/-- info: def Distillery.BlockLoopTest.retS : N Unit :=
condState (fun x => x == 0)
  (forIn { } PUnit.unit fun x x_1 =>
    condState (fun x => x == 0)
      (do
        set 1
        throw 0)
      (throw 1))
  (throw 0) -/
#guard_msgs in
#print retS

end Distillery.BlockLoopTest
