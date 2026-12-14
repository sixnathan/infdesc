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
id: strong-induction.even-or-odd
title: Two steps back
new_theorems: Nat.strong_induction_on
blocked_theorems: Nat.even_or_odd'
---

# Intro

**Strong induction.** To prove `P n` for all `n`, prove `P n` assuming `P m` for every `m < n`.
For `n = 0` the assumption is empty, so no separate base case is needed.

```
induction x using Nat.strong_induction_on with
| _ x hx => ...
```

gives `hx : ∀ y < x, P y`. Use it as `hx y hy` with `hy : y < x`, often `(by omega)`.
-/

/-- Every natural number $n$ can be written as $2k$ or $2k+1$. -/
theorem strong_even_or_odd (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  hint "Use the new kind of induction."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with`, then `| _ n ih =>` on the next line."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Which smaller number tells you the parity of `n`? When does it exist?"
    hint (hidden := true) "`n - 2` works, but only when `n ≥ 2`."
    hint (hidden := true) "Try `by_cases h : n < 2`."
    by_cases h : n < 2
    · hint "Which `k` works when `n` is `0` or `1`?"
      hint (hidden := true) "`k = 0` works."
      hint (hidden := true) "Try `use 0`, then `omega`."
      use 0
      omega
    · hint "Now `n ≥ 2`. Which smaller case settles the parity of `n`?"
      hint (hidden := true) "`n - 2 < n`, so apply `ih` to `n - 2`."
      hint (hidden := true) "Try `obtain ⟨k, hk⟩ := ih (n - 2) (by omega)`."
      obtain ⟨k, hk⟩ := ih (n - 2) (by omega)
      hint "`n - 2` is `2 * k` or `2 * k + 1`. Which `k` works for `n`?"
      hint (hidden := true) "If `n - 2 = 2 * k`, then `n = 2 * (k + 1)`."
      hint (hidden := true) "Try `use k + 1`, then `omega`."
      use k + 1
      omega

/-!
# Conclusion

The claim for `n - 1` tells you only the *other* parity. Strong induction let you jump back two steps instead.

# On paper
By strong induction on $n$. If $n < 2$, then $n = 2 \cdot 0$ or $n = 2 \cdot 0 + 1$. If $n \ge 2$, then $n - 2$ is a natural number smaller than $n$, so by the induction hypothesis $n - 2 = 2k$ or $n - 2 = 2k + 1$ for some $k$. Then $n = 2(k+1)$ or $n = 2(k+1) + 1$, as required.
-/
