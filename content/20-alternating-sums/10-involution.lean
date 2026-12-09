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

An **involution** is a map $g$ with $g(g(x)) = x$. The **involution principle**: if $g$ is an
involution of the finite set $s$ such that

* $f(x) + f(g(x)) = 0$ for every $x$ (paired terms cancel), and
* $g(x) \neq x$ whenever $f(x) \neq 0$ (no nonzero term is paired with itself),

then $\sum_{x \in s} f(x) = 0$.

Mathlib's statement is `Finset.sum_involution`. After `apply Finset.sum_involution g` you get
four goals, in this order:

1. `f x + f (g x) = 0`;
2. `f x ≠ 0 → g x = x → False`, nonzero terms are not fixed;
3. `g x ∈ s`, so $g$ maps $s$ into $s$;
4. `g (g x) = x`, so $g$ is an involution.

(The map takes a membership proof as a second argument, hence the `fun i _ => ...` below.)

Here $s = \{0, \ldots, n\}$, $f(i) = n - 2i$ and $g(i) = n - i$. Since $n - i$ is a subtraction in
`ℕ` that gets cast to `ℤ`, you will need

    Nat.cast_sub : m ≤ n → ((n - m : ℕ) : ℤ) = n - m
-/

/-- $\sum_{i=0}^{n} (n - 2i) = 0$. -/
theorem alternating_sums_involution (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((n : ℤ) - 2 * i) = 0 := by
  hint "Pair the term `i` with the term `n - i`: `apply Finset.sum_involution (fun i _ => n - i)`."
  apply Finset.sum_involution (fun i _ => n - i)
  · hint "Paired terms cancel. You will need `i ≤ n`, which comes from `hi`. Start with `intro i hi`
    and `rw [Finset.mem_range] at hi`."
    intro i hi
    rw [Finset.mem_range] at hi
    hint "Now push the cast through the subtraction: `rw [Nat.cast_sub (by omega)]`, then `ring`."
    rw [Nat.cast_sub (by omega)]
    ring
  · hint "Nonzero terms are not fixed. Introduce everything: `intro i hi h1 h2`. Then show the term
    is zero after all, contradicting `h1`."
    intro i hi h1 h2
    hint "Use `apply {h1}` to turn the goal into `n - 2 * i = 0`."
    apply h1
    rw [Finset.mem_range] at hi
    hint "From `{h2} : n - i = i` (in `ℕ`), `omega` gets `2 * i = n`. Record that, then rewrite."
    have h3 : 2 * i = n := by omega
    hint (hidden := true) "Try `rw [← {h3}]`, then `push_cast` and `ring`."
    rw [← h3]
    push_cast
    ring
  · hint "The map stays inside `range (n + 1)`. Rewrite membership everywhere and use `omega`."
    hint (hidden := true) "Try `intro i hi`, `rw [Finset.mem_range] at hi ⊢`, `omega`."
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · hint "Applying the map twice gives back `i`: `n - (n - i) = i` when `i ≤ n`."
    intro i hi
    rw [Finset.mem_range] at hi
    omega

/-!
# Conclusion

The term $n - 2i$ is matched with $n - 2(n-i) = -(n - 2i)$. The only possible fixed point,
$i = n/2$, has term $0$, which is exactly what the second condition allows.

The same principle underlies the book's proof that an alternating sum of binomial coefficients
vanishes: toggling one fixed element pairs subsets of even and odd size.
-/
