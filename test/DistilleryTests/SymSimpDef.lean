import Distillery.Tactic.VCGen.Command

/-!
# `sym_simp_def` on terms that are no programs

`sym_simp_def` defines a constant as the `Sym.simp` normal form of a term, with the equation `.eq`.
The test pins the forms of its `using` clause: the default variant with extra theorems, a variant
of `register_sym_simp` with `pre` and `post` simprocs, a `Sym.simp` set in a variant, the simprocs
and the discharger that Distillery adds to the language of variants, and a definition whose type
has a universe parameter.
-/

set_option linter.unusedVariables false

namespace SymSimpDefTest

@[sym_simp] theorem add_zero_sym (n : Nat) : n + 0 = n := Nat.add_zero n

theorem mul_one' (n : Nat) : n * 1 = n := Nat.mul_one n

theorem two_mul' (n : Nat) : 2 * n = n + n := Nat.two_mul n

-- The default variant rewrites with `@[sym_simp]`, and the extra theorems after it.
sym_simp_def arith (x : Nat) : Nat from (x + 0) * 1 using [mul_one']

/-- info: def SymSimpDefTest.arith : Nat → Nat :=
fun x => x -/
#guard_msgs in #print arith

register_sym_simp onlyMulOne where
  post := rewrite [mul_one']

-- A variant without `@[sym_simp]` keeps `x + 0`.
sym_simp_def arithOnly (x : Nat) : Nat from (x + 0) * 1 using onlyMulOne

/-- info: def SymSimpDefTest.arithOnly : Nat → Nat :=
fun x => x + 0 -/
#guard_msgs in #print arithOnly

register_sym_simp withSet where
  post := rewrite sym_simp >> rewrite [mul_one']

-- A variant names the set `sym_simp`.
sym_simp_def arithSet (x : Nat) : Nat from (x + 0) * 1 using withSet

/-- info: def SymSimpDefTest.arithSet : Nat → Nat :=
fun x => x -/
#guard_msgs in #print arithSet

register_sym_simp twoMul where
  pre := rewrite [two_mul']

-- A `pre` rule rewrites before the subterms are visited, an extra theorem after.
sym_simp_def prePost (x : Nat) : Nat from 2 * (x * 1) using twoMul [mul_one']

/-- info: def SymSimpDefTest.prePost : Nat → Nat :=
fun x => x + x -/
#guard_msgs in #print prePost

theorem pos_of_lt (n m : Nat) (h : n < m) : (if 0 < m then n else 0) = n := by grind

register_sym_simp reduce where
  pre := beta >> proj >> matcher >> reduce_control
  post := ground >> ctor_eq
  discharger := self_or_grind

-- Distillery's simprocs reduce the beta-redex, the projection, the match and the condition, and
-- `ctor_eq` reduces the equation of two distinct constructors to `False`.
sym_simp_def reduced (x : Nat) : Prop from
  (fun y => (y, x).2 = (match some x with | some z => z | none => 0)) x ∧
    (if True then some x else none) = some 1 ∧ (some x = none)
  using reduce

/-- info: def SymSimpDefTest.reduced : Nat → Prop :=
fun x => True ∧ some x = some 1 ∧ False -/
#guard_msgs in #print reduced

-- `self_or_grind` closes the side condition `x < x + 1` of an extra theorem.
sym_simp_def discharged (x : Nat) : Nat from if 0 < x + 1 then x else 0 using reduce [pos_of_lt]

/-- info: def SymSimpDefTest.discharged : Nat → Nat :=
fun x => x -/
#guard_msgs in #print discharged

universe u

-- A universe parameter of the type.
sym_simp_def len {α : Type u} (l : List α) : Nat from (l ++ []).length using [List.append_nil]

/-- info: SymSimpDefTest.len.eq.{u} {α : Type u} (l : List α) : (l ++ []).length = len l -/
#guard_msgs in #check len.eq

end SymSimpDefTest
