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
id: strong-induction.interval-cases
title: Checking finitely many cases
new_tactics: interval_cases
disabled_tactics: nlinarith
goal_form: intro h h2
---

# Intro

When a natural number `a` has known bounds, `interval_cases a` makes one goal per possible value,
with `a` replaced by that value.

```
interval_cases a <;> norm_num
```

`t1 <;> t2` runs `t2` on every goal that `t1` produces.
-/

/-- If $n < 4$ and $n^2 = 9$, then $n = 3$. -/
theorem strong_interval_cases (n : ℕ) :
    n < 4 → n * n = 9 → n = 3 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h h2`."
  intro h h2
  hint "`n` has only a few possible values."
  hint (hidden := true) "Split with `interval_cases n`, and close every case with `<;>`."
  hint (hidden := true) "Try `interval_cases n <;> omega`."
  interval_cases n <;> omega

/-!
# Conclusion

`interval_cases` reads the bounds from hypotheses like `h : n < 4`. In `ℕ`, `0 ≤ n` comes for free. If a bound is missing, add it with `have`.

# On paper
Since $n$ is a natural number with $n < 4$, it is one of $0, 1, 2, 3$, whose squares are $0, 1, 4, 9$. Only $n = 3$ has $n^2 = 9$, so $n = 3$.
-/
