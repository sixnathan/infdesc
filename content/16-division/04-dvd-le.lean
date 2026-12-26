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
id: division.dvd-le
title: Divisors are not bigger
new_theorems: Nat.le_of_dvd dvd_antisymm
disabled_theorems: Nat.le_of_dvd dvd_antisymm
goal_form: intro h hb
---

# Intro

Back to ℕ. A divisor of a *positive* number is at most that number.

> The hypothesis `0 < b` matters: every number divides `0`.
-/

/-- If $a \mid b$ and $b > 0$, then $a \le b$ (for natural numbers). -/
theorem division_dvd_le (a b : ℕ) :
    a ∣ b → 0 < b → a ≤ b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hb`."
  intro h hb
  hint "What does `h` give you?"
  hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := h`."
  obtain ⟨k, rfl⟩ := h
  hint "Why is `a ≤ a * k`? What does `hb` say about `k`?"
  hint (hidden := true) "`hb` rules out `k = 0`. Split cases on `k`."
  hint (hidden := true) "Try `rcases k with _ | m`."
  rcases k with _ | m
  · hint "Here `hb` says `0 < a * 0`. Is that possible?"
    hint (hidden := true) "It is absurd. Try `linarith`."
    linarith
  · hint "The goal `a ≤ a * (m + 1)` is a nonlinear inequality."
    hint (hidden := true) "Try `nlinarith`."
    nlinarith

/-!
# Conclusion

This is `Nat.le_of_dvd`. Its cousin `dvd_antisymm` says two natural numbers that divide
each other are equal. On ℤ they agree only up to sign.

# On paper

Since $a \mid b$, write $b = ak$ with $k \in \mathbb{N}$. If $k = 0$ then $b = 0$, contradicting
$b > 0$. So $k \ge 1$, and since $a \ge 0$ we get $a = a \cdot 1 \le a \cdot k = b$.
-/
