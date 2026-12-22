import Distillery.Refinement.WhileLoop

/-!
# `zip_with_add` at the memory level

The C function

```c
size_t zip_with_add(const int *a, size_t len_a, const int *b, size_t len_b, int *out) {
    size_t n = len_a < len_b ? len_a : len_b;
    for (size_t i = 0; i < n; i++) out[i] = a[i] + b[i];
    return n;
}
```

runs in the monad `M`, whose state holds the locals and the heap. This module defines the memory
model and the primitives `getSize` and `setSize` on the locals, each with a `@[spec]` triple. `DistilleryTests.Corpus.ZipL1L2` states refinements of these
programs.
-/

open Std.WP Lean.Order Distillery

set_option experimental.vcgen true

namespace Zip

abbrev Addr := Nat

abbrev I    := Int32                          -- C `int`

structure Heap where
  data  : Addr → I
  valid : Addr → Bool                         -- heap type description: where c_guard succeeds

abbrev Ident := String

inductive Value                               -- minimal untyped value domain (cf. CLight's CVal)
  | int  (v : I)
  | ptr  (a : Addr)
  | size (n : USize)
  deriving Inhabited

/-- The `size_t` payload of a value, and `0` for the other values. -/
def Value.toSize : Value → USize
  | .size n => n
  | _ => 0

@[simp, distill_simp] theorem Value.toSize_size (n : USize) : (Value.size n).toSize = n := rfl

attribute [distill_simp] Option.get!_some Option.some.injEq Value.size.injEq exists_eq'

abbrev Locals := Ident → Option Value

structure State where
  locals : Locals
  heap   : Heap

abbrev M := StateT State Demonic                    -- state (locals + heap) + Demonic; no ExceptT

/-- Read a `size_t` local; Demonic if missing or wrong type. -/
def getSize (x : Ident) : M USize := do
  match (← get).locals x with | some (.size n) => pure n | _ => Demonic.fail

/-- Write a `size_t` local. -/
def setSize (x : Ident) (n : USize) : M Unit :=
  modify fun s => { s with locals := fun y => if y = x then some (.size n) else s.locals y }

@[spec] theorem setSize_spec (x : Ident) (n : USize) (post : Unit → State → Prop) :
    ⦃fun s => post ⟨⟩ { s with locals := fun y => if y = x then some (.size n) else s.locals y }⦄
      setSize x n ⦃post⦄ := by
  vcgen [setSize]
  assumption

/-- `getSize`'s `wp`, as a function of the state: reading a present `size_t` extracts its value,
Demonic otherwise. -/
theorem wp_getSize (x : Ident) (Q : USize → State → Prop) (E : EStack⟨⟩) (s : State) :
    wp (getSize x) Q E s = match s.locals x with | some (.size n) => Q n s | _ => (⊥ : Prop) := by
  rw [getSize, MonadicWP.wp_bind_eq]
  simp only [StateT.wp_apply_eq, StateT.run, get, getThe, MonadStateOf.get, StateT.get, Demonic.wp_pure_eq]
  cases hl : s.locals x with
  | none => simp [StateT.lift, liftM, monadLift, MonadLift.monadLift]
  | some v =>
    cases v with
    | size n => rfl
    | ptr a => simp [StateT.lift, liftM, monadLift, MonadLift.monadLift]
    | int i => simp [StateT.lift, liftM, monadLift, MonadLift.monadLift]

@[spec] theorem getSize_spec (x : Ident) (post : USize → State → Prop) :
    ⦃fun s => (∃ n, s.locals x = some (.size n)) ∧ post (s.locals x).get!.toSize s⦄
      getSize x ⦃post⦄ := by
  refine ⟨fun s ⟨⟨n, hn⟩, h⟩ => ?_⟩
  rw [wp_getSize, hn]
  simpa [hn] using h

end Zip
