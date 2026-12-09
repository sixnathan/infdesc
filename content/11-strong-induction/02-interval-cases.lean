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
---

# Intro

Strong induction proofs often end up with a few small cases to check by hand. When `n` is a
natural number with known bounds, the tactic `interval_cases n` makes one goal for each
possible value, with `n` replaced by that value.

You then need to close every goal. `t1 <;> t2` runs `t1` and then `t2` on **every** goal that
`t1` produced, so `interval_cases n <;> omega` handles all cases at once.
-/

/-- If $n < 4$ and $n^2 = 9$, then $n = 3$. -/
theorem strong_interval_cases (n : ℕ) (h : n < 4) (h2 : n * n = 9) : n = 3 := by
  hint "`interval_cases n` tries `n = 0, 1, 2, 3`. Follow it with `<;> omega` to finish each
    case."
  hint (hidden := true) "`interval_cases n <;> omega`"
  interval_cases n <;> omega

/-!
# Conclusion

`interval_cases` finds the bounds by itself, from hypotheses like `h : n < 4` (and `0 ≤ n`, which
is automatic in `ℕ`). If it complains, add the missing bound as a hypothesis with `have`.
-/
