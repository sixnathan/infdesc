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
id: numbers.calc
title: Step by step
new_tactics: calc
disabled_tactics: linarith nlinarith
---

# Intro

Written calculations are chains: `A = B = C`, each step with its own reason. Lean's `calc`
writes such a chain, with a proof after each step. For example, given `h : x * y = 5`:

```
calc x * (y + 1) = x * y + x := by ring
  _ = 5 + x := by rw [h]
```

The `_` stands for the right-hand side of the previous line. Steps can mix `=`, `≤` and `<`,
and the conclusion is the first expression related to the last.
-/

/-- If $a - b = 3$, then $a^2 - b^2 = 3(a + b)$. -/
theorem numbers_calc (a b : ℤ) (h : a - b = 3) : a ^ 2 - b ^ 2 = 3 * (a + b) := by
  hint "Neither `ring` (which ignores `h`) nor `rw [h]` (no `a - b` in the goal yet) works alone. How could you make `a - b` appear?"
  hint (hidden := true) "Use a `calc` chain: first factorise `a ^ 2 - b ^ 2` (by `ring`), then use `h` in a second step."
  hint (hidden := true) "Try `calc a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring`, and on the next line `_ = 3 * (a + b) := by rw [h]`."
  calc a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    _ = 3 * (a + b) := by rw [h]

/-!
# Conclusion

`calc` makes long computations readable, and each step can use whatever tactic suits it.
-/
