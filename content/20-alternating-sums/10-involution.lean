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
id: alternating-sums.involution
title: The involution principle
new_theorems: Finset.sum_involution Nat.cast_sub
---

# Intro

**The involution principle.** Let $g$ be an *involution* of $s$, so $g(g(x)) = x$. If paired
terms cancel, $f(x) + f(g(x)) = 0$, and no nonzero term is paired with itself, then
$\sum_{x \in s} f(x) = 0$. The map also takes a membership proof:

```
apply Finset.sum_involution (fun i _ => g i)
```

leaves four goals: paired terms cancel, nonzero terms are not fixed, `g i ∈ s`, `g (g i) = i`.
For casts of a subtraction, `Nat.cast_sub : m ≤ n → ((n - m : ℕ) : ℤ) = n - m`.
-/

/-- $\sum_{i=0}^{n} (n - 2i) = 0$. -/
theorem alternating_sums_involution (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((n : ℤ) - 2 * i) = 0 := by
  hint "Pair each term with another one that cancels it."
  hint (hidden := true) "The term for `n - i` is minus the term for `i`."
  hint (hidden := true) "Try `apply Finset.sum_involution (fun i _ => n - i)`."
  apply Finset.sum_involution (fun i _ => n - i)
  · hint "Paired terms cancel. Get `i ≤ n` from the membership hypothesis."
    hint (hidden := true) "Try `intro i hi`, then `rw [Finset.mem_range] at hi`."
    intro i hi
    rw [Finset.mem_range] at hi
    hint "Now push the cast through the subtraction."
    hint (hidden := true) "`Nat.cast_sub` does it; its side condition holds `by omega`."
    hint (hidden := true) "Try `rw [Nat.cast_sub (by omega)]`, then `ring`."
    rw [Nat.cast_sub (by omega)]
    ring
  · hint "Nonzero terms are not fixed: a fixed point would have term zero."
    hint (hidden := true) "Try `intro i hi h1 h2`, then show the term is zero."
    intro i hi h1 h2
    hint "`{h1}` says the term is not zero. Aim to show that it is."
    hint (hidden := true) "Try `apply {h1}`."
    apply h1
    rw [Finset.mem_range] at hi
    hint "`{h2} : n - i = i` makes `i` a fixed point. What does that say about `n`?"
    hint (hidden := true) "From `{h2}`, `omega` gets `2 * i = n`. Record it."
    hint (hidden := true) "Try `have h3 : 2 * i = n := by omega`."
    have h3 : 2 * i = n := by omega
    hint "Now replace `n` using `{h3}`."
    hint (hidden := true) "Try `rw [← {h3}]`, then `push_cast` and `ring`."
    rw [← h3]
    push_cast
    ring
  · hint "The map stays inside `range (n + 1)`."
    hint (hidden := true) "Rewrite membership everywhere with `Finset.mem_range`, then `omega`."
    hint (hidden := true) "Try `intro i hi`, `rw [Finset.mem_range] at hi ⊢`, `omega`."
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · hint "Applying the map twice gives back `i`: `n - (n - i) = i` when `i ≤ n`."
    hint (hidden := true) "Try `intro i hi`, `rw [Finset.mem_range] at hi`, `omega`."
    intro i hi
    rw [Finset.mem_range] at hi
    omega

/-!
# Conclusion

The only possible fixed point, $i = n/2$, has term $0$: exactly what the second condition
allows.

# On paper
Let $X = \{0, \ldots, n\}$, $f(i) = n - 2i$ and $g(i) = n - i$. For $i \in X$ we have $g(i) \in X$ and $g(g(i)) = i$, so $g$ is an involution of $X$. Paired terms cancel: $f(i) + f(n - i) = (n - 2i) + (n - 2(n - i)) = 0$. If $g(i) = i$ then $n = 2i$, so $f(i) = 0$; hence no nonzero term is a fixed point. By the involution principle, $\sum_{i=0}^{n} (n - 2i) = 0$.
-/
