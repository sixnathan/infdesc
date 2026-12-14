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
id: counting.symmetry
title: Symmetry
new_theorems: Nat.choose_symm
disabled_tactics: simp norm_num decide
blocked_theorems: Nat.choose_symm_add Nat.choose_symm_of_eq_add
---

# Intro

**Symmetry.** Choosing the $k$ elements to *take* is choosing the $n-k$ to *leave behind*.
Taking complements is a bijection, so $\binom{n}{n-k} = \binom{n}{k}$ for $k \le n$.

```
Nat.choose_symm : k ≤ n → n.choose (n - k) = n.choose k
```

This level states it without subtraction.
-/

/-- $\binom{n+k}{n} = \binom{n+k}{k}$. -/
theorem counting_symmetry (n k : ℕ) : (n + k).choose n = (n + k).choose k := by
  hint "The top number is `n + k`. Get the symmetry lemma for it."
  hint (hidden := true) "Feed `Nat.choose_symm` the fact `show k ≤ n + k by omega`."
  hint (hidden := true) "Try `have h := Nat.choose_symm (show k ≤ n + k by omega)`."
  have h := Nat.choose_symm (show k ≤ n + k by omega)
  hint "`{h}` mentions `n + k - k`, which is `n`."
  hint (hidden := true) "Rewrite inside `{h}` with a `show … by omega` fact."
  hint (hidden := true) "Try `rw [show n + k - k = n by omega] at {h}`."
  rw [show n + k - k = n by omega] at h
  hint "Compare `{h}` with the goal."
  hint (hidden := true) "Try `exact {h}`."
  exact h

/-!
# Conclusion

`show P by tac` proves a small fact on the spot. It is the usual way to feed side conditions to
`rw` and to lemmas.

# On paper
Let $N = n + k$. Since $k \le N$, the symmetry of binomial coefficients gives $\binom{N}{N - k} = \binom{N}{k}$. But $N - k = n$, so $\binom{n+k}{n} = \binom{n+k}{k}$. (Combinatorially: taking complements is a bijection between the $n$-element and the $k$-element subsets of an $(n+k)$-element set.)
-/
