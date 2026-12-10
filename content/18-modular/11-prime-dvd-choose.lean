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

Two new facts about factorials. Clearing denominators in `C(n, k) = n! / (k! (n - k)!)` gives

`Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k ! * (n - k)! = n !`,

and a prime divides a factorial only if it is one of the factors:

`Nat.Prime.dvd_factorial hp : p ∣ n ! ↔ p ≤ n`.
-/

open scoped Nat

/-- If $p$ is prime and $0 < k < p$, then $p \mid \binom{p}{k}$. -/
theorem prime_dvd_choose (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  hint "Strategy: `p` divides `p! = C(p, k) * k! * (p - k)!`, so by Euclid's lemma it divides one
  of the three factors; it can't divide `k!` or `(p - k)!`, as `k` and `p - k` are less than `p`."
  hint (hidden := true) "Record the factorial identity `Nat.choose_mul_factorial_mul_factorial`; it
  needs `k ≤ p`."
  hint (hidden := true) "Try `have h := Nat.choose_mul_factorial_mul_factorial hkp.le`."
  have h := Nat.choose_mul_factorial_mul_factorial hkp.le
  hint "Show that `p` divides the left-hand side of `h`."
  hint (hidden := true) "State `have hdvd : p ∣ p.choose k * k ! * (p - k)! := by`; inside, `rw [h]`
  leaves `p ∣ p !`."
  hint (hidden := true) "`have hdvd : p ∣ p.choose k * k ! * (p - k)! := by rw [h]; exact Nat.dvd_factorial hp.pos (Nat.le_refl p)`."
  have hdvd : p ∣ p.choose k * k ! * (p - k)! := by
    rw [h]
    exact Nat.dvd_factorial hp.pos (Nat.le_refl p)
  hint "Apply Euclid's lemma to the product in `hdvd`."
  hint (hidden := true) "`hp.dvd_mul : p ∣ m * n ↔ p ∣ m ∨ p ∣ n` splits off the last factor."
  hint (hidden := true) "Try `rcases hp.dvd_mul.mp hdvd with h1 | h1`."
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · hint "`p ∣ p.choose k * k !`: one more product."
    hint (hidden := true) "Try `rcases hp.dvd_mul.mp h1 with h2 | h2`."
    rcases hp.dvd_mul.mp h1 with h2 | h2
    · hint "This case is the goal."
      hint (hidden := true) "Try `exact h2`."
      exact h2
    · hint "`p ∣ k !` is impossible. Why?"
      hint (hidden := true) "By `Nat.Prime.dvd_factorial`, it would mean `p ≤ k`, but `k < p`."
      hint (hidden := true) "`have := (Nat.Prime.dvd_factorial hp).mp h2`, then `omega`."
      have := (Nat.Prime.dvd_factorial hp).mp h2
      omega
  · hint "`p ∣ (p - k) !` is impossible too."
    hint (hidden := true) "By `Nat.Prime.dvd_factorial`, it would mean `p ≤ p - k`, but `k > 0`."
    hint (hidden := true) "`have := (Nat.Prime.dvd_factorial hp).mp h1`, then `omega`."
    have := (Nat.Prime.dvd_factorial hp).mp h1
    omega

/-!
# Conclusion

This result is now in your inventory as `prime_dvd_choose`. Primality matters: `C(4, 2) = 6`
is not a multiple of `4`.
-/
