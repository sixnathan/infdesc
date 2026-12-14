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
id: modular.zmod
title: The integers modulo n
new_definitions: ZMod
new_theorems: ZMod.intCast_eq_intCast_iff
disabled_tactics: decide simp norm_num
---

# Intro

The congruence classes modulo `n` form a number system of their own, `ZMod n` (the book's
`ℤ/nℤ`). Classes add and multiply through representatives; the last few levels make that well
defined. An integer `a` gives its class `(a : ZMod n)`, and two classes are equal exactly when
the integers are congruent:

```
ZMod.intCast_eq_intCast_iff a b n : (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [ZMOD n]
```
-/

/-- Adding $n$ does not change the class of $a$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem modular_zmod (a : ℤ) (n : ℕ) : ((a + n : ℤ) : ZMod n) = (a : ZMod n) := by
  hint "Turn the equation into a congruence, then into a divisibility."
  hint (hidden := true) "Rewrite with `ZMod.intCast_eq_intCast_iff`, then `Int.modEq_iff_dvd`."
  hint (hidden := true) "Try `rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]`."
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  hint "Simplify the difference `a - (a + ↑n)`."
  hint (hidden := true) "`a - (a + n) = n * (-1)`."
  hint (hidden := true) "Try `use -1`, then `ring`."
  use -1
  ring

/-!
# Conclusion

In `ZMod n` congruences are equations, so `ring` and rewriting work directly. In `ZMod 7`,
`3 * 5 = 1`, so `3⁻¹ = 5`.

# On paper

Two integers have the same class modulo $n$ exactly when they are congruent modulo $n$. Since
$(a + n) - a = n = n \cdot 1$, we have $a + n \equiv a$ (mod $n$), so $a + n$ and $a$ have the
same class.
-/
