import Distillery.Tactic.VCGen.Command

/-!
# `sym_simp_synth` on terms that are no programs

`synth_def a xs : T from c = a by sym_simp_synth v [ts]` defines `a` as the `Sym.simp` normal form
of the term `c`, with the equation `a.synth_spec`. The test pins the forms of the arguments of
`sym_simp_synth`: the default variant with extra theorems, a variant of `register_sym_simp` with
`pre` and `post` simprocs, a `Sym.simp` set in a variant, the simprocs that Distillery adds to the
language of variants, and a definition whose type has a universe parameter.
-/

set_option linter.unusedVariables false

namespace SymSimpSynthTest

@[sym_simp] theorem add_zero_sym (n : Nat) : n + 0 = n := Nat.add_zero n

theorem mul_one' (n : Nat) : n * 1 = n := Nat.mul_one n

theorem two_mul' (n : Nat) : 2 * n = n + n := Nat.two_mul n

-- The default variant rewrites with `@[sym_simp]`, and the extra theorems after it.
synth_def arith (x : Nat) : Nat from (x + 0) * 1 = arith by sym_simp_synth [mul_one']

/-- info: def SymSimpSynthTest.arith : Nat → Nat :=
fun x => x -/
#guard_msgs in #print arith

register_sym_simp onlyMulOne where
  post := rewrite [mul_one']

-- A variant without `@[sym_simp]` keeps `x + 0`.
synth_def arithOnly (x : Nat) : Nat from (x + 0) * 1 = arithOnly by sym_simp_synth onlyMulOne

/-- info: def SymSimpSynthTest.arithOnly : Nat → Nat :=
fun x => x + 0 -/
#guard_msgs in #print arithOnly

register_sym_simp withSet where
  post := rewrite sym_simp >> rewrite [mul_one']

-- A variant names the set `sym_simp`.
synth_def arithSet (x : Nat) : Nat from (x + 0) * 1 = arithSet by sym_simp_synth withSet

/-- info: def SymSimpSynthTest.arithSet : Nat → Nat :=
fun x => x -/
#guard_msgs in #print arithSet

register_sym_simp twoMul where
  pre := rewrite [two_mul']

-- A `pre` rule rewrites before the subterms are visited, an extra theorem after.
synth_def prePost (x : Nat) : Nat from 2 * (x * 1) = prePost by sym_simp_synth twoMul [mul_one']

/-- info: def SymSimpSynthTest.prePost : Nat → Nat :=
fun x => x + x -/
#guard_msgs in #print prePost

register_sym_simp reduce where
  pre := beta >> proj >> reduce_control
  post := ground >> ctor_eq

-- Distillery's simprocs reduce the beta-redex, the projection, the match and the condition, and
-- `ctor_eq` reduces the equation of two distinct constructors to `False`.
synth_def reduced (x : Nat) : Prop from
  ((fun y => (y, x).2 = (match some x with | some z => z | none => 0)) x ∧
    (if True then some x else none) = some 1 ∧ (some x = none)) = reduced
  by sym_simp_synth reduce

/-- info: def SymSimpSynthTest.reduced : Nat → Prop :=
fun x => x = x ∧ some x = some 1 ∧ False -/
#guard_msgs in #print reduced

universe u

-- A universe parameter of the type.
synth_def len {α : Type u} (l : List α) : Nat from (l ++ []).length = len
  by sym_simp_synth [List.append_nil]

/-- info: SymSimpSynthTest.len.synth_spec.{u} {α : Type u} (l : List α) : (l ++ []).length = len l -/
#guard_msgs in #check len.synth_spec

end SymSimpSynthTest
