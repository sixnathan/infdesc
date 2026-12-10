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
id: modular.self-inverse
title: Square roots of one
new_theorems: mul_eq_zero sub_eq_zero eq_neg_of_add_eq_zero_left
provides: true
blocked_theorems: mul_self_eq_one_iff mul_self_eq_mul_self_iff Units.inv_eq_self_iff
---

# Intro

On to **Wilson's theorem**: `n > 1` is prime exactly when `(n - 1)! ≡ -1 (mod n)`. The
proof that primes satisfy it pairs each of `1, …, p - 1` with its inverse modulo `p`. Only
the numbers that are their own inverse are left unpaired, and there are just two of them
(the book's Exercise 7.3.38): if `a * a ≡ 1 (mod p)`, then `a ≡ 1` or `a ≡ -1`.

We work in `ZMod p`, where congruences are equations. The hypothesis `[Fact (Nat.Prime p)]`
says that `p` is prime in a form Lean uses automatically: it makes `ZMod p` a field, where
a product is zero only if a factor is:

`mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`.

Also new: `sub_eq_zero : a - b = 0 ↔ a = b` and
`eq_neg_of_add_eq_zero_left : a + b = 0 → a = -b`.
-/

/-- If $p$ is prime and $x^2 = 1$ in $\mathbb{Z}/p\mathbb{Z}$, then $x = 1$ or $x = -1$. -/
theorem self_inverse_mod_prime (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) (h : x * x = 1) :
    x = 1 ∨ x = -1 := by
  hint "Turn `x * x = 1` into a product equal to zero."
  hint (hidden := true) "`(x - 1) * (x + 1) = x * x - 1 = 0`. State
  `have h2 : (x - 1) * (x + 1) = 0 := by` and prove it with a `calc`."
  hint (hidden := true) "```
have h2 : (x - 1) * (x + 1) = 0 := by
  calc (x - 1) * (x + 1) = x * x - 1 := by ring
    _ = 0 := by rw [h]; ring
```"
  have h2 : (x - 1) * (x + 1) = 0 := by
    calc (x - 1) * (x + 1) = x * x - 1 := by ring
      _ = 0 := by rw [h]; ring
  hint "In a field, a product is zero only if one of the factors is."
  hint (hidden := true) "Try `rcases mul_eq_zero.mp h2 with h3 | h3`."
  rcases mul_eq_zero.mp h2 with h3 | h3
  · hint "`x - 1 = 0`, so `x = 1`."
    hint (hidden := true) "`left`, then `exact sub_eq_zero.mp h3`."
    left
    exact sub_eq_zero.mp h3
  · hint "`x + 1 = 0`, so `x = -1`."
    hint (hidden := true) "`right`, then `exact eq_neg_of_add_eq_zero_left h3`."
    right
    exact eq_neg_of_add_eq_zero_left h3

/-!
# Conclusion

Now in your inventory as `self_inverse_mod_prime`. Primality matters: modulo `8`, all of
`1, 3, 5, 7` square to `1`.
-/
