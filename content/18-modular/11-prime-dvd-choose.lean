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
id: modular.prime-dvd-choose
title: A prime divides its binomial coefficients
new_theorems: Nat.choose_mul_factorial_mul_factorial Nat.Prime.dvd_factorial
provides: true
blocked_theorems: Nat.Prime.dvd_choose_self Nat.Prime.dvd_choose Nat.Prime.dvd_choose_add
goal_form: intro hp hk hkp
---

# Intro

Fermat's little theorem rests on this fact, the book's Exercise 7.2.5. Row `7` of Pascal's
triangle: `1, 7, 21, 35, 35, 21, 7, 1`.

`p` divides `p! = C(p, k) * k! * (p - k)!`. By Euclid's lemma it divides a
factor, and it can't divide `k!` or `(p - k)!`, whose factors are all below `p`. Two new facts:

```
Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k ! * (n - k)! = n !
Nat.Prime.dvd_factorial hp : p ∣ n ! ↔ p ≤ n
```
-/

open scoped Nat

/-- If $p$ is prime and $0 < k < p$, then $p \mid \binom{p}{k}$. -/
theorem prime_dvd_choose (p k : ℕ) :
    Nat.Prime p → 0 < k → k < p → p ∣ p.choose k := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp hk hkp`."
  intro hp hk hkp
  hint "Record the factorial identity for `C(p, k)`."
  hint (hidden := true) "It needs `k ≤ p`, which is `hkp.le`."
  hint (hidden := true) "Try `have h := Nat.choose_mul_factorial_mul_factorial hkp.le`."
  have h := Nat.choose_mul_factorial_mul_factorial hkp.le
  hint "Show that `p` divides the left-hand side of `h`."
  hint (hidden := true) "State it with `have`; inside, `rw [h]` leaves `p ∣ p !`."
  hint (hidden := true) "Try `have hdvd : p ∣ p.choose k * k ! * (p - k)! := by rw [h]; exact Nat.dvd_factorial hp.pos (Nat.le_refl p)`."
  have hdvd : p ∣ p.choose k * k ! * (p - k)! := by
    rw [h]
    exact Nat.dvd_factorial hp.pos (Nat.le_refl p)
  hint "Apply Euclid's lemma to the product in `hdvd`."
  hint (hidden := true) "`hp.dvd_mul : p ∣ m * n ↔ p ∣ m ∨ p ∣ n`."
  hint (hidden := true) "Try `rcases hp.dvd_mul.mp hdvd with h1 | h1`."
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · hint "`p ∣ p.choose k * k !`: one more product."
    hint (hidden := true) "Try `rcases hp.dvd_mul.mp h1 with h2 | h2`."
    rcases hp.dvd_mul.mp h1 with h2 | h2
    · hint "This case is the goal."
      hint (hidden := true) "Try `exact h2`."
      exact h2
    · hint "`p ∣ k !` is impossible. Why?"
      hint (hidden := true) "It would mean `p ≤ k`, but `k < p`."
      hint (hidden := true) "Try `have := (Nat.Prime.dvd_factorial hp).mp h2`, then `omega`."
      have := (Nat.Prime.dvd_factorial hp).mp h2
      omega
  · hint "`p ∣ (p - k) !` is impossible too."
    hint (hidden := true) "It would mean `p ≤ p - k`, but `k > 0`."
    hint (hidden := true) "Try `have := (Nat.Prime.dvd_factorial hp).mp h1`, then `omega`."
    have := (Nat.Prime.dvd_factorial hp).mp h1
    omega

/-!
# Conclusion

Now in your inventory as `prime_dvd_choose`. Primality matters: `C(4, 2) = 6` is not a
multiple of `4`.

# On paper

Since $k \le p$, we have $p! = \binom{p}{k} \cdot k! \cdot (p - k)!$, and $p \mid p!$. By Euclid's
lemma, $p$ divides $\binom{p}{k}$, $k!$ or $(p - k)!$.

A prime dividing $m!$ divides one of the factors $1, \ldots, m$, hence is at most $m$. Since
$k < p$, $p \nmid k!$; and since $k > 0$, $p - k < p$, so $p \nmid (p - k)!$. The only possibility
left is $p \mid \binom{p}{k}$.
-/
