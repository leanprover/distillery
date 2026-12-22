module

public import Lean.Elab.Command

/-!
# Counters of a run of `distill`

With `set_option distill.profile true`, a run of `distill` counts the calls of the steps that the
engine marks with `Profile.measure`, or with `Profile.start` and `Profile.stop`, and adds their wall
time and their instructions. At the end of the run, `distill` reports one line for each step as an
information message: the name of the step, the number of calls, the milliseconds and the millions of instructions. A step
includes the steps that it calls. For example, `rule construction` includes
`rule construction: schematic`.

The instructions come from the clock that `Profile.setClock` installs. The bench driver installs the
hardware counter of `bench/ffi/instructions.c`. Without a clock, the instructions are `0`.

With the option off, a marked step costs one read of an `IO.Ref`.
-/

public section

open Lean

register_option distill.profile : Bool := {
  defValue := false
  descr := "count the calls, the time and the instructions of the steps of a run of `distill`"
}

namespace Distillery.Tactic.Distill.Profile

structure Counter where
  count : Nat := 0
  ns : Nat := 0
  instr : Nat := 0

structure Mark where
  ns : Nat
  instr : UInt64

initialize enabledRef : IO.Ref Bool ← IO.mkRef false
initialize countersRef : IO.Ref (Std.HashMap String Counter) ← IO.mkRef {}
initialize orderRef : IO.Ref (Array String) ← IO.mkRef #[]
initialize clockRef : IO.Ref (BaseIO UInt64) ← IO.mkRef (pure 0)

def setClock (clock : BaseIO UInt64) : BaseIO Unit := clockRef.set clock

def start : BaseIO (Option Mark) := do
  unless ← enabledRef.get do return none
  return some ⟨← IO.monoNanosNow, ← (← clockRef.get)⟩

def stop (mark : Option Mark) (key : Unit → String) : BaseIO Unit := do
  let some m := mark | return
  let ns := (← IO.monoNanosNow) - m.ns
  let instr := ((← (← clockRef.get)) - m.instr).toNat
  let key := key ()
  let counters ← countersRef.get
  if !counters.contains key then orderRef.modify (·.push key)
  let c := counters.getD key {}
  countersRef.set (counters.insert key { count := c.count + 1, ns := c.ns + ns, instr := c.instr + instr })

@[inline] def measure {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    (key : Unit → String) (k : m α) : m α := do
  let mark ← (start : BaseIO _)
  if mark.isNone then return ← k
  let a ← k
  stop mark key
  return a

def counters : BaseIO (Array (String × Counter)) := do
  let counters ← countersRef.get
  return (← orderRef.get).map fun k => (k, counters.getD k {})

def report : BaseIO String := do
  let mut lines := #[]
  for (k, c) in ← counters do
    let mi := c.instr / 100000
    lines := lines.push s!"{k}: {c.count} calls, {c.ns / 1000000} ms, {mi / 10}.{mi % 10} M"
  return "\n".intercalate lines.toList

def withProfile {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    [MonadOptions m] [MonadLog m] [AddMessageContext m] (k : m α) : m α := do
  unless distill.profile.get (← getOptions) do return ← k
  (do countersRef.set {}; orderRef.set #[]; enabledRef.set true : BaseIO Unit)
  let a ← tryFinally k (enabledRef.set false : BaseIO Unit)
  logInfo m!"distill.profile:\n{← report}"
  return a

end Distillery.Tactic.Distill.Profile
