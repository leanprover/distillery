import Distillery.Demonic

/-!
# The public interface of `Demonic`

The `wp` of each operation, the absorption of undefined behaviour by `bind`, the miracle `magic`,
and program equality through `wp` (`Demonic.ext`). Only the public interface is used.
-/

open Std.WP

namespace Distillery.DemonicTests

example (Q : Nat → Prop) : wp (Demonic.fail : Demonic Nat) Q estack⟨⟩ = False := rfl

example (p Q : Nat → Prop) : wp (Demonic.select p) Q estack⟨⟩ = ∀ a, p a → Q a := rfl

example (Q : Nat → Prop) : wp (Demonic.unknown : Demonic Nat) Q estack⟨⟩ = ∀ a, Q a :=
  Demonic.wp_unknown_eq Q _

example (Q : Nat → Prop) : wp (Demonic.magic : Demonic Nat) Q estack⟨⟩ = True :=
  Demonic.wp_magic_eq Q _

example (g : Prop) (Q : Unit → Prop) : wp (Demonic.assert g) Q estack⟨⟩ = (g ∧ Q ()) := rfl

example (g : Prop) (Q : Unit → Prop) : wp (Demonic.assume g) Q estack⟨⟩ = (g → Q ()) :=
  Demonic.wp_assume_eq g Q _

-- A failed `assert` is undefined behaviour, a failed `assume` has no outcome.
example : Demonic.assert False = Demonic.fail := Demonic.assert_of_neg id
example : Demonic.assume False = Demonic.magic := Demonic.assume_of_neg id

-- One failing branch makes the whole program fail.
example : (Demonic.unknown >>= fun b : Bool => if b then Demonic.fail else pure 1) = Demonic.fail :=
  Demonic.ext fun _ _ => propext ⟨fun h => by rw [Demonic.wp_bind_eq] at h; simpa using h true trivial, fun h => by simp at h⟩

-- A singleton `select` is `pure`.
example (a : Nat) : Demonic.select (· = a) = pure a :=
  Demonic.ext fun _ _ => propext ⟨fun h => h a rfl, fun h _ hb => hb ▸ h⟩

-- `select` composes: two choices are one choice over the reachable values.
example : (Demonic.select (· < 2) >>= fun n => Demonic.select (· = n + 1))
    = Demonic.select (fun m => 0 < m ∧ m < 3) := by
  refine Demonic.ext fun Q _ => propext ⟨fun h m ⟨h0, h3⟩ => ?_, fun h n hn m hm => ?_⟩
  · exact h (m - 1) (by omega) m (by omega)
  · exact h m (by omega)

end Distillery.DemonicTests
