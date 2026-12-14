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
id: alternating-sums.telescoping
title: Telescoping sums
new_theorems: Finset.sum_range_zero
blocked_theorems: Finset.sum_range_induction
---

# Intro

**Telescoping.** In $f(1) - f(0) + f(2) - f(1) + \cdots + f(n) - f(n-1)$ each term cancels part
of the next, and only $f(n) - f(0)$ survives.

`Finset.sum_range_zero` rewrites the empty sum over `range 0` to `0`.
-/

/-- $\sum_{i=0}^{n-1} \bigl(f(i+1) - f(i)\bigr) = f(n) - f(0)$. -/
theorem alternating_sums_telescoping (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  hint "Going to `n + 1` adds one term and turns `f n` into `f (n + 1)`."
  hint (hidden := true) "Induct on `n`."
  hint (hidden := true) "Try `induction n with`, then `| zero => ...` and `| succ n ih => ...`."
  induction n with
  | zero =>
    hint "The sum is empty."
    hint (hidden := true) "Try `rw [Finset.sum_range_zero]`, then `ring`."
    rw [Finset.sum_range_zero]
    ring
  | succ n ih =>
    hint "Peel off the last term and use the induction hypothesis."
    hint (hidden := true) "`Finset.sum_range_succ` peels it off; `ring` tidies up."
    hint (hidden := true) "Try `rw [Finset.sum_range_succ, {ih}]`, then `ring`."
    rw [Finset.sum_range_succ, ih]
    ring

/-!
# On paper
By induction on $n$. For $n = 0$ the sum is empty, so both sides are $0$. Suppose $\sum_{i=0}^{n-1} (f(i+1) - f(i)) = f(n) - f(0)$. Splitting off the last term,
$$\sum_{i=0}^{n} (f(i+1) - f(i)) = f(n) - f(0) + f(n+1) - f(n) = f(n+1) - f(0),$$
which is the claim for $n + 1$.
-/
