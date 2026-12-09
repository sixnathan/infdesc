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
---

# Intro

Fermat's little theorem rests on a fact about binomial coefficients (the book's Exercise
7.2.5): if `p` is prime and `0 < k < p`, then `p ∣ C(p, k)`. Look at row `7` of Pascal's
triangle: `1, 7, 21, 35, 35, 21, 7, 1`.

Why? Clearing denominators in `C(p, k) = p! / (k! (p - k)!)` gives

`Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k ! * (n - k)! = n !`.

The prime `p` divides `p!`, so by Euclid's lemma it divides `C(p, k)`, or `k!`, or `(p - k)!`.
But a prime divides a factorial only if it is one of the factors:

`Nat.Prime.dvd_factorial hp : p ∣ n ! ↔ p ≤ n`,

and `k` and `p - k` are both less than `p`.
-/

open scoped Nat

/-- If $p$ is prime and $0 < k < p$, then $p \mid \binom{p}{k}$. -/
theorem prime_dvd_choose (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  hint "First record the factorial identity: `have h := Nat.choose_mul_factorial_mul_factorial hkp.le`."
  have h := Nat.choose_mul_factorial_mul_factorial hkp.le
  hint "Now show that `p` divides the left-hand side of `h`, by rewriting it to `p !`."
  hint (hidden := true) "`have hdvd : p ∣ p.choose k * k ! * (p - k)! := by rw [h]; exact Nat.dvd_factorial hp.pos (Nat.le_refl p)`."
  have hdvd : p ∣ p.choose k * k ! * (p - k)! := by
    rw [h]
    exact Nat.dvd_factorial hp.pos (Nat.le_refl p)
  hint "Euclid's lemma splits off the last factor: `rcases hp.dvd_mul.mp hdvd with h1 | h1`."
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · hint "`p ∣ p.choose k * k !`: split again."
    rcases hp.dvd_mul.mp h1 with h2 | h2
    · exact h2
    · hint "`p ∣ k !` would mean `p ≤ k`: use `Nat.Prime.dvd_factorial`."
      hint (hidden := true) "`have := (Nat.Prime.dvd_factorial hp).mp h2`, then `omega`."
      have := (Nat.Prime.dvd_factorial hp).mp h2
      omega
  · hint "`p ∣ (p - k) !` would mean `p ≤ p - k`, impossible since `k > 0`."
    hint (hidden := true) "`have := (Nat.Prime.dvd_factorial hp).mp h1`, then `omega`."
    have := (Nat.Prime.dvd_factorial hp).mp h1
    omega

/-!
# Conclusion

This result is now in your inventory as `prime_dvd_choose`. Primality matters: `C(4, 2) = 6`
is not a multiple of `4`.
-/
