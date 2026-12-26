import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod

/-!
---
id: modular.modeq-mul
title: Multiplying congruences
new_theorems: Int.ModEq.mul Int.ModEq.mul_left Int.ModEq.mul_right
disabled_theorems: Int.ModEq.mul Int.ModEq.mul_left Int.ModEq.mul_right
disabled_tactics: simp
goal_form: intro h1 h2
---

# Intro

Congruences can be multiplied too. The algebra needs one more idea than for addition.
-/

/-- If $a \equiv b$ and $c \equiv d \pmod n$, then $ac \equiv bd \pmod n$. -/
theorem modular_modeq_mul (n a b c d : ℤ) :
    a ≡ b [ZMOD n] → c ≡ d [ZMOD n] → a * c ≡ b * d [ZMOD n] := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "Start as for addition: divisibility form, then unpack the hypotheses."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd] at *`, then `obtain ⟨k, hk⟩ := h1` and `obtain ⟨l, hl⟩ := h2`."
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  hint "Write `b * d - a * c` in terms of `d - c` and `b - a`."
  hint (hidden := true) "Add and subtract `b * c`: `b * (d - c) + c * (b - a)`."
  hint (hidden := true) "Try `use b * l + c * k`."
  use b * l + c * k
  hint "Prove the equation in steps, with a `calc`."
  hint (hidden := true) "Expand by `ring`, rewrite with `hk` and `hl`, `ring` again."
  hint (hidden := true) "```
calc b * d - a * c = b * (d - c) + c * (b - a) := by ring
  _ = b * (n * l) + c * (n * k) := by rw [hk, hl]
  _ = n * (b * l + c * k) := by ring
```"
  calc b * d - a * c = b * (d - c) + c * (b - a) := by ring
    _ = b * (n * l) + c * (n * k) := by rw [hk, hl]
    _ = n * (b * l + c * k) := by ring

/-!
# Conclusion

So `≡` respects `+` and `*`. Inside a sum or product, any number may be replaced by a
congruent one: this is what makes modular arithmetic work.

# On paper

By hypothesis $a - b = nk$ and $c - d = nl$ for some integers $k, l$. Adding and subtracting
$ad$,
$$ac - bd = a(c - d) + d(a - b) = n(al + dk).$$
So $n \mid ac - bd$, that is, $ac \equiv bd$ (mod $n$).
-/
