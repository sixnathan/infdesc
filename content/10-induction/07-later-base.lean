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
id: induction.later-base
title: Starting later
new_theorems: Nat.le_induction
goal_form: intro hn
---

# Intro

$2n + 1 < 2^n$ fails for $n = 0, 1, 2$ but holds from $3$ on. Induction can start at any base:

```
induction a, ha using Nat.le_induction with
| base => ...
| succ k hk ih => ...
```

For `ha : 5 ≤ a`, the `base` case is the statement for `5`, and the step gets
`hk : 5 ≤ k` and `ih`.
-/

open Nat

/-- For every natural number $n \geq 3$, $2n + 1 < 2^n$. -/
theorem induction_later_base (n : ℕ) :
    3 ≤ n → 2 * n + 1 < 2 ^ n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint "The statement only holds from `3` on. Where should the induction start?"
  hint (hidden := true) "Start at `3`, using `Nat.le_induction` with `hn`."
  hint (hidden := true) "Try `induction n, hn using Nat.le_induction with | base => ... | succ k hk ih => ...`."
  induction n, hn using Nat.le_induction with
  | base =>
    hint "Base case: `7 < 8`."
    hint (hidden := true) "Try `norm_num`."
    norm_num
  | succ k hk ih =>
    hint "Write `2 ^ (k + 1)` in terms of `2 ^ k`, then combine hypotheses."
    hint (hidden := true) "After `pow_succ`, it follows linearly from `ih` and `hk`."
    hint (hidden := true) "Try `rw [pow_succ]` and then `linarith`."
    rw [pow_succ]
    linarith

/-!
# Conclusion

The step needs $2(k+1) + 1 \le 2(2k + 1)$, which uses $k \ge 1$. From base $0$ there is nothing to start from: the statement is false there.

# On paper
By induction on $n$, starting at $n = 3$. For $n = 3$, $2 \cdot 3 + 1 = 7 < 8 = 2^3$. Let $k \ge 3$ and suppose $2k + 1 < 2^k$. Then
$$2^{k+1} = 2 \cdot 2^k > 2(2k+1) = 4k + 2 \ge 2k + 3 = 2(k+1) + 1,$$
where the last inequality uses $k \ge 1$. So the statement holds for $k+1$, and by induction for every $n \ge 3$.
-/
