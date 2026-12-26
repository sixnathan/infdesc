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
id: numbers.sq-even
title: Squares and parity
new_theorems: Int.even_or_odd'
goal_form: intro h
---

# Intro

The classical proof that √2 is irrational supposes $\sqrt 2 = a / b$ and derives $a^2 = 2b^2$.
Its key step: then $a$ is even. Every integer is even or odd:

```
Int.even_or_odd' n : ∃ k, n = 2 * k ∨ n = 2 * k + 1
```
-/

/-- If $a^2 = 2b^2$ for integers $a, b$, then $2 \mid a$. -/
theorem numbers_sq_even (a b : ℤ) :
    a ^ 2 = 2 * b ^ 2 → 2 ∣ a := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Every integer is even or odd. Which inventory theorem gives the cases?"
  hint (hidden := true) "Split `a` into `2k` and `2k + 1` with `Int.even_or_odd' a`."
  hint (hidden := true) "Try `obtain ⟨k, hk | hk⟩ := Int.even_or_odd' a`."
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' a
  · hint "If `a = 2k`, then `k` is the witness."
    hint (hidden := true) "Try `use k`."
    use k
  · hint "Can an odd `a` satisfy `h`? Look for a contradiction."
    hint (hidden := true) "Substitute `hk` into `h`. An odd square is odd."
    hint (hidden := true) "Try `rw [hk] at h`."
    rw [hk] at h
    hint "Derive an equation saying that an even number equals `-1`."
    hint (hidden := true) "`linarith` finds it, treating `k ^ 2` and `b ^ 2` as unknowns."
    hint (hidden := true) "Try `have h2 : 2 * (2 * k ^ 2 + 2 * k - b ^ 2) = -1 := by linarith`."
    have h2 : 2 * (2 * k ^ 2 + 2 * k - b ^ 2) = -1 := by linarith
    hint "Twice an integer is never `-1`. Which tactic knows that?"
    hint (hidden := true) "Try `omega`."
    omega

/-!
# Conclusion

In the first case `use k` closed the goal by itself: what remained was exactly `hk`.

# On paper
Suppose $a^2 = 2b^2$. By the division theorem, $a = 2k$ or $a = 2k + 1$ for some integer $k$. If $a = 2k$, then $2 \mid a$ and we are done. Suppose instead $a = 2k + 1$. Then $a^2 = 4k^2 + 4k + 1$, so $4k^2 + 4k + 1 = 2b^2$, which rearranges to
$$2(2k^2 + 2k - b^2) = -1.$$
This says $-1$ is even. But $-1 = 2 \cdot (-1) + 1$ leaves remainder $1$ on division by $2$, so it is not even, a contradiction. Hence $2 \mid a$.
-/
