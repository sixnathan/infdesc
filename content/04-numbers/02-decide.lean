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
id: numbers.decide
title: Divisibility by computation
new_tactics: decide
new_definitions: Dvd
---

# Intro

**Definition (divisibility).** For integers $a$ and $b$, $a$ *divides* $b$, written $a \mid b$,
if $b = ak$ for some integer $k$: $b$ is a multiple of $a$. For example $3 \mid 12$ (take $k = 4$),
$3 \nmid 10$, and $a \mid 0$ for every $a$ (take $k = 0$).

For specific small numbers this is a finite check, and `decide` runs it.

Type `\|` or `\mid` for ∣.

> `∣` is not the ordinary bar `|`.
-/

/-- $3$ does not divide $100$. -/
theorem numbers_decide : ¬ (3 : ℕ) ∣ 100 := by
  hint "A finite check about specific numbers. Which tactic runs one?"
  hint (hidden := true) "Try `decide`."
  decide

/-!
# Conclusion

`decide` needs specific, small numbers. It fails with variables, with real numbers, and when
the computation is large.

# On paper
Suppose for contradiction that $3 \mid 100$, so $100 = 3k$ for some natural number $k$. Since $3 \cdot 33 = 99 < 100$, we have $k > 33$, so $k \ge 34$ and $3k \ge 102 > 100$, a contradiction. Hence $3 \nmid 100$. (Equivalently, $100 = 33 \cdot 3 + 1$, so by the uniqueness part of the division theorem the remainder of $100$ on division by $3$ is $1$, not $0$.)
-/
