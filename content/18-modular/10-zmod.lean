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
`ℤ/nℤ`). Its elements are the classes `[0], [1], …, [n - 1]`, and you add and multiply
classes by adding and multiplying representatives. The previous levels are exactly what makes
this well defined.

Every integer `a` gives an element `(a : ZMod n)`, its class, and two integers give the same
class exactly when they are congruent:

`ZMod.intCast_eq_intCast_iff a b n : (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [ZMOD n]`.
-/

/-- Adding $n$ does not change the class of $a$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem modular_zmod (a : ℤ) (n : ℕ) : ((a + n : ℤ) : ZMod n) = (a : ZMod n) := by
  hint "Turn the equation in `ZMod n` into a congruence, then into a divisibility."
  hint (hidden := true) "Rewrite with `ZMod.intCast_eq_intCast_iff`, then with `Int.modEq_iff_dvd`."
  hint (hidden := true) "Try `rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]`."
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  hint "The goal is `↑n ∣ a - (a + ↑n)`. Simplify the difference."
  hint (hidden := true) "`a - (a + n) = n * (-1)`."
  hint (hidden := true) "`use -1` and `ring`."
  use -1
  ring

/-!
# Conclusion

In `ZMod n` congruences become equations, so all the usual algebra (`ring`, rewriting) works
directly. For instance in `ZMod 7`, `3 * 5 = 1`, so `3⁻¹ = 5`.
-/
