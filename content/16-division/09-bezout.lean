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
id: division.bezout
title: Bézout's lemma
new_theorems: Nat.gcd_eq_gcd_ab Nat.gcd_zero_left Nat.eq_zero_or_pos Nat.cast_add Nat.cast_mul
disabled_theorems: Nat.gcd_eq_gcd_ab
blocked_theorems: Int.gcd_eq_gcd_ab Int.gcd_dvd_iff Nat.xgcd_val
---

# Intro

**Bézout's lemma**: for all natural numbers `a` and `b` there are *integers* `x`, `y` with
`gcd(a, b) = a * x + b * y`.

*Strong* induction (from the Strong induction world) lets you assume the statement for every
number smaller than `a`, not only `a - 1`. In Lean:
`induction n using Nat.strong_induction_on with | _ n ih => …`, and then
`ih : ∀ m < n, …`. Adding `generalizing x` after the variable keeps `x` arbitrary in `ih`.

Remember `Nat.gcd_rec m n : Nat.gcd m n = Nat.gcd (n % m) m` and
`Nat.div_add_mod m n : n * (m / n) + m % n = m`.

The statement mixes ℕ and ℤ: a small arrow `↑a` means "the natural number `a` viewed as an
integer". To move these arrows through sums and products, use `Nat.cast_add` and
`Nat.cast_mul` (`↑(m + n) = ↑m + ↑n` and `↑(m * n) = ↑m * ↑n`).
-/

/-- Bézout: $\gcd(a, b) = ax + by$ for some integers $x$, $y$. -/
theorem division_bezout (a b : ℕ) : ∃ x y : ℤ, (Nat.gcd a b : ℤ) = a * x + b * y := by
  hint "Run the Euclidean algorithm backwards: get coefficients for the smaller pair
    `(b % a, a)` first."
  hint (hidden := true) "Use strong induction on `a`, keeping `b` general (the induction
    hypothesis must apply to a different second number)."
  hint (hidden := true) "Try `induction a using Nat.strong_induction_on generalizing b with
    | _ a ih => …`."
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    hint "There is no smaller pair when the algorithm has stopped. When does it stop?"
    hint (hidden := true) "Split on whether `a` is `0` or positive."
    hint (hidden := true) "`rcases Nat.eq_zero_or_pos a with rfl | ha`."
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · hint "What is `Nat.gcd 0 b`?"
      hint (hidden := true) "`Nat.gcd 0 b = b`, so take `x = 0`, `y = 1`."
      hint (hidden := true) "`use 0, 1`, then `rw [Nat.gcd_zero_left]` and `ring`."
      use 0, 1
      rw [Nat.gcd_zero_left]
      ring
    · hint "Which smaller number can the induction hypothesis be used on?"
      hint (hidden := true) "Apply the induction hypothesis to the remainder `b % a`, which is
        smaller than `a`, paired with `a`."
      hint (hidden := true) "`obtain ⟨x, y, h⟩ := ih (b % a) (Nat.mod_lt b ha) a`."
      obtain ⟨x, y, h⟩ := ih (b % a) (Nat.mod_lt b ha) a
      hint "`h` is about `b % a`, the goal about `b`. How are they related?"
      hint (hidden := true) "Get the division of `b` by `a` as an equation between integers."
      hint (hidden := true) "`have hb : ((a * (b / a) + b % a : ℕ) : ℤ) = b := by rw [Nat.div_add_mod]`,
      then `rw [Nat.cast_add, Nat.cast_mul] at hb`."
      have hb : ((a * (b / a) + b % a : ℕ) : ℤ) = b := by rw [Nat.div_add_mod]
      rw [Nat.cast_add, Nat.cast_mul] at hb
      hint "`gcd(a, b) = gcd(b % a, a) = (b % a) * x + a * y`. Substitute `b % a = b - a * q`,
        with `q = b / a`, and collect the multiples of `a` and of `b`."
      hint (hidden := true) "The coefficients are `y - q * x` for `a` and `x` for `b`."
      hint (hidden := true) "`use y - (b / a : ℕ) * x, x`, then `rw [Nat.gcd_rec, h, ← hb]` and `ring`."
      use y - (b / a : ℕ) * x, x
      rw [Nat.gcd_rec, h, ← hb]
      ring

/-!
# Conclusion

A beautiful consequence: a number divides both `a` and `b` exactly when it divides
`gcd(a, b)`, and `gcd(a, b)` is the *smallest* positive value of `a * x + b * y`.

Lean computes the coefficients with the extended Euclidean algorithm:
`Nat.gcd_eq_gcd_ab a b : ↑(Nat.gcd a b) = ↑a * Nat.gcdA a b + ↑b * Nat.gcdB a b`.
-/
