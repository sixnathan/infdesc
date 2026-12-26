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
id: numbers.norm-num
title: Arithmetic with fractions
new_tactics: norm_num
---

# Intro

**Definition.** A *rational number* is a quotient $a/b$ of integers $a$ and $b$ with $b \neq 0$,
and $\mathbb{Q}$ is the set of them. Different fractions can name the same number:
$\tfrac{1}{2} = \tfrac{2}{4}$.

`norm_num` (normalise numerals) evaluates arithmetic with specific numbers in any number
system: sums, products, powers, fractions, and comparisons between them.
-/

/-- $\frac{2}{3} + \frac{1}{6} = \frac{5}{6}$, and $\frac{5}{6} < 1$. -/
theorem numbers_norm_num : (2 : ℚ) / 3 + 1 / 6 = 5 / 6 ∧ (5 : ℚ) / 6 < 1 := by
  hint "Both parts are calculations with specific fractions."
  hint (hidden := true) "Try `norm_num`."
  norm_num

/-!
# Conclusion

When `rfl` or `decide` fail on a numerical goal, try `norm_num`. It also knows facts about `∣`
and primes. Inside a term, `(by norm_num)` proves such a fact in place.

# On paper
Writing both fractions over the common denominator $6$,
$$\frac{2}{3} + \frac{1}{6} = \frac{4}{6} + \frac{1}{6} = \frac{5}{6}.$$
For the inequality, $1 - \frac{5}{6} = \frac{1}{6} > 0$, so $\frac{5}{6} < 1$.
-/
