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
id: counting.hockey-stick
title: "Boss: the hockey stick"
new_theorems: Finset.sum_range_succ Finset.sum_range_one
disabled_tactics: simp decide
blocked_theorems: Nat.sum_Icc_choose Nat.sum_range_add_choose
---

# Intro

**The hockey stick identity.** Add a column of Pascal's triangle from the top down to row $n$.
The total is the entry diagonally below the last one:
$$\sum_{i=0}^{n} \binom{i}{k} = \binom{n+1}{k+1}.$$
A $(k+1)$-subset of $\{0, \ldots, n\}$ is its largest element $i$ plus a $k$-subset of
$\{0, \ldots, i-1\}$.

```
Finset.sum_range_succ : ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n
Finset.sum_range_one : ∑ k ∈ range 1, f k = f 0
```
-/

/-- The hockey stick identity: $\sum_{i=0}^{n}\binom{i}{k}=\binom{n+1}{k+1}$. -/
theorem counting_hockey_stick (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), i.choose k = (n + 1).choose (k + 1) := by
  hint "Induct on `n`, with Pascal's rule in the inductive step."
  hint (hidden := true) "Try `induction n with`, then `| zero => ...` and `| succ n ih => ...`."
  induction n with
  | zero =>
    hint "A sum over `range (0 + 1)` has one term."
    hint (hidden := true) "Try `rw [Finset.sum_range_one]`."
    rw [Finset.sum_range_one]
    hint "Both sides depend on whether `k = 0`."
    hint (hidden := true) "Split with `cases k`. Each case is `rfl`."
    hint (hidden := true) "Try `cases k with`, then `| zero => rfl` and `| succ k => rfl`."
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    hint "Peel off the last term, then use the induction hypothesis."
    hint (hidden := true) "`Finset.sum_range_succ` peels off the last term."
    hint (hidden := true) "Try `rw [Finset.sum_range_succ, {ih}]`."
    rw [Finset.sum_range_succ, ih]
    hint "The right side now has the shape of Pascal's rule."
    hint (hidden := true) "Expand with `Nat.choose_succ_succ' (n + 1) k`, then `ring`."
    hint (hidden := true) "Try `rw [Nat.choose_succ_succ' (n + 1) k]`, then `ring`."
    rw [Nat.choose_succ_succ' (n + 1) k]
    ring

/-!
# Conclusion

The induction step is the counting argument in disguise: the new term $\binom{n+1}{k}$ counts
the subsets whose largest element is $n+1$.

# On paper
Fix $k$ and induct on $n$. For $n = 0$ the left side is $\binom{0}{k}$ and the right side is $\binom{1}{k+1}$; both are $1$ if $k = 0$ and $0$ if $k \ge 1$. Now suppose $\sum_{i=0}^{n} \binom{i}{k} = \binom{n+1}{k+1}$. Splitting off the last term and using this,
$$\sum_{i=0}^{n+1} \binom{i}{k} = \binom{n+1}{k+1} + \binom{n+1}{k} = \binom{n+2}{k+1}$$
by Pascal's rule, which is the identity for $n + 1$.
-/
