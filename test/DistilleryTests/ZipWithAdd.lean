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

has the denotation `zipL1` in the monad `M`, whose state holds the locals and the heap. This module
defines the memory model, the primitives on locals and on the heap, the loop `loopL1` with the body
`stepL1`, and the loop relation `invL2` between the concrete state and a counter with a heap. Each
primitive has a `@[spec]` triple. `DistilleryTests.Corpus.ZipL1L2` states refinements of these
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

/-- Memory load (well-defined only after `c_guard`). -/
def load (p : Addr) : M I := do return (← get).heap.data p

/-- Memory store. -/
def store (p : Addr) (v : I) : M Unit :=
  modify fun s => { s with heap.data := fun a => if a = p then v else s.heap.data a }

/-- The parser's `c_guard`: Demonic unless `p` is a valid pointer. -/
def cguard (p : Addr) : M Unit := do if (← get).heap.valid p then pure () else Demonic.fail

/-- Read a `size_t` local; Demonic if missing or wrong type. -/
def getSize (x : Ident) : M USize := do
  match (← get).locals x with | some (.size n) => pure n | _ => Demonic.fail

/-- Read a pointer local; Demonic if missing or wrong type. -/
def getPtr (x : Ident) : M Addr := do
  match (← get).locals x with | some (.ptr a) => pure a | _ => Demonic.fail

/-- Write a `size_t` local. -/
def setSize (x : Ident) (n : USize) : M Unit :=
  modify fun s => { s with locals := fun y => if y = x then some (.size n) else s.locals y }

/-- The loop guard: `i < n`, reading both from the locals. -/
def guardL1 : State → Bool := fun s =>
  match s.locals "i", s.locals "n" with
  | some (.size i), some (.size n) => decide (i < n)
  | _, _ => false

/-- The loop body: `out[i] = a[i] + b[i]; i++`, with a `c_guard` before each access. -/
def stepL1 : M Unit := do
  let i   ← getSize "i"
  let a   ← getPtr "a"
  let b   ← getPtr "b"
  let out ← getPtr "out"
  cguard (a + i.toNat);   let x ← load (a + i.toNat)
  cguard (b + i.toNat);   let y ← load (b + i.toNat)
  cguard (out + i.toNat); store (out + i.toNat) (x + y)     -- Int32 wrapping +, no overflow guard
  setSize "i" (i + 1)

/-- The L1 loop `for (; i < n; i++)`. -/
noncomputable def loopL1 : M Unit := do
  while' guardL1 (← get) do stepL1

/-- L1 denotation of `zip_with_add`. -/
noncomputable def zipL1 : M USize := do
  let la ← getSize "len_a"
  let lb ← getSize "len_b"
  setSize "n" (min la lb)              -- size_t n = len_a < len_b ? len_a : len_b;
  setSize "i" 0
  loopL1                                              -- for (i = 0; i < n; i++)
  getSize "n"                                            -- return n;

/-- Single-cell heap update. -/
def Heap.upd (h : Heap) (p : Addr) (v : I) : Heap :=
  { h with data := fun a => if a = p then v else h.data a }

/-- The loop invariant: the abstract counter and heap match the concrete `i` local and heap, and the
pointer/bound locals hold their fixed values. -/
@[grind] def invL2 (a b out : Addr) (n : USize) : State → USize × Heap → Prop := fun s p =>
  s.heap = p.2 ∧ s.locals "i" = some (.size p.1) ∧ s.locals "n" = some (.size n) ∧
  s.locals "a" = some (.ptr a) ∧ s.locals "b" = some (.ptr b) ∧ s.locals "out" = some (.ptr out)

@[spec] theorem getPtr_spec (x : Ident) (post : Addr → State → Prop) :
    ⦃fun s => wp (Prog := M Addr) (match s.locals x with | some (.ptr a) => pure a | _ => Demonic.fail)
      post ⊥ s⦄ getPtr x ⦃post⦄ := by
  vcgen (stepLimit := 3) [getPtr]
  assumption

@[spec] theorem cguard_spec (p : Addr) (post : Unit → State → Prop) :
    ⦃fun s => wp (Prog := M Unit) (if s.heap.valid p then pure () else Demonic.fail) post ⊥ s⦄
      cguard p ⦃post⦄ := by
  vcgen (stepLimit := 3) [cguard]
  assumption

@[spec] theorem load_spec (p : Addr) (post : I → State → Prop) :
    ⦃fun s => post (s.heap.data p) s⦄ load p ⦃post⦄ := by
  vcgen [load]

@[spec] theorem store_spec (p : Addr) (v : I) (post : Unit → State → Prop) :
    ⦃fun s => post ⟨⟩ { s with heap := s.heap.upd p v }⦄ store p v ⦃post⦄ := by
  vcgen [store]
  assumption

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
