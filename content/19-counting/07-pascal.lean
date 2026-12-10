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
id: counting.pascal
title: Pascal's rule
new_theorems: Nat.choose_succ_succ'
disabled_tactics: simp norm_num decide
---

# Intro

Pick a $(k+1)$-element subset of $\{0, 1, \ldots, n\}$. Either it contains the element $n$ or it
doesn't.

* If it contains $n$, the rest is a $k$-element subset of $\{0, \ldots, n-1\}$: $\binom{n}{k}$ ways.
* If not, it is a $(k+1)$-element subset of $\{0, \ldots, n-1\}$: $\binom{n}{k+1}$ ways.

By the sum principle we get **Pascal's rule**
$$\binom{n+1}{k+1} = \binom{n}{k} + \binom{n}{k+1}.$$

In Lean this is `Nat.choose_succ_succ'`.
-/

/-- $\binom{n+1}{2} = \binom{n}{2} + n$. -/
theorem counting_pascal (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  hint "Lean sees `2` as `1 + 1`, so the left-hand side has the shape of Pascal's rule."
  hint (hidden := true) "Rewrite with `Nat.choose_succ_succ'`."
  hint (hidden := true) "Try `rw [Nat.choose_succ_succ']`."
  rw [Nat.choose_succ_succ']
  hint "One term is `n.choose 1`. How many 1-element subsets does an `n`-element set have?"
  hint (hidden := true) "`Nat.choose_one_right` says `n.choose 1 = n`. Rewrite with it; then the
  two sides differ only in the order of addition."
  hint (hidden := true) "Try `rw [Nat.choose_one_right]` followed by `ring` (or `omega`)."
  rw [Nat.choose_one_right]
  ring

/-!
# Conclusion

Unwinding this further gives $\binom{n+1}{2} = 0 + 1 + \cdots + n$, the triangular numbers.
-/
