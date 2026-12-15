import Distillery.Tactic.VCGen.Command

/-!
# `sym_simp_def` on terms that are no programs

`sym_simp_def` defines a constant as the `Sym.simp` normal form of a term, with the equation `.eq`.
The test pins the forms of its rule clause: the `pre` and `post` rules, the default set
`@[sym_simp]`, `using only`, a `Sym.simp` set named among the rules, and a definition whose type
has a universe parameter.
-/

set_option linter.unusedVariables false

namespace SymSimpDefTest

@[sym_simp] theorem add_zero_sym (n : Nat) : n + 0 = n := Nat.add_zero n

theorem mul_one' (n : Nat) : n * 1 = n := Nat.mul_one n

theorem two_mul' (n : Nat) : 2 * n = n + n := Nat.two_mul n

-- `post` rule and the default set `@[sym_simp]`.
sym_simp_def arith (x : Nat) : Nat from (x + 0) * 1 using pre [] post [mul_one']

/-- info: def SymSimpDefTest.arith : Nat → Nat :=
fun x => x -/
#guard_msgs in #print arith

-- `using only` leaves out `@[sym_simp]`, so `x + 0` stays.
sym_simp_def arithOnly (x : Nat) : Nat from (x + 0) * 1 using only pre [] post [mul_one']

/-- info: def SymSimpDefTest.arithOnly : Nat → Nat :=
fun x => x + 0 -/
#guard_msgs in #print arithOnly

-- A `Sym.simp` set among the rules: `sym_simp` under `using only` brings `add_zero_sym` back.
sym_simp_def arithSet (x : Nat) : Nat from (x + 0) * 1 using only pre [] post [sym_simp, mul_one']

/-- info: def SymSimpDefTest.arithSet : Nat → Nat :=
fun x => x -/
#guard_msgs in #print arithSet

-- A `pre` rule rewrites before the subterms are visited, a `post` rule after.
sym_simp_def prePost (x : Nat) : Nat from 2 * (x * 1) using only pre [two_mul'] post [mul_one']

/-- info: def SymSimpDefTest.prePost : Nat → Nat :=
fun x => x + x -/
#guard_msgs in #print prePost

universe u

-- A universe parameter of the type.
sym_simp_def len {α : Type u} (l : List α) : Nat from (l ++ []).length
  using pre [] post [List.append_nil]

/-- info: SymSimpDefTest.len.eq.{u} {α : Type u} (l : List α) : (l ++ []).length = len l -/
#guard_msgs in #check len.eq

end SymSimpDefTest
