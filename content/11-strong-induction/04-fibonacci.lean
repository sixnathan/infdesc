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
id: strong-induction.fibonacci
title: Fibonacci numbers
new_theorems: fib_zero fib_one fib_add_two
new_definitions: fib
---

# Intro

The Fibonacci numbers $0, 1, 1, 2, 3, 5, 8, 13, \dots$ are defined by a recursion that looks
back two steps:

$$F_0 = 0,\quad F_1 = 1,\quad F_{n+2} = F_n + F_{n+1}.$$

So proofs about them naturally use strong induction with two base cases.

**Claim.** $F_n < 2^n$. Splitting `n` three ways, as `0`, `1`, or `m + 2`, is a job for
`rcases n with _ | _ | m`.
-/

/-- The Fibonacci numbers: `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib n + fib (n + 1)`. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

lemma fib_zero : fib 0 = 0 := rfl

lemma fib_one : fib 1 = 1 := rfl

lemma fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

/-- For every $n$, $F_n < 2^n$. -/
theorem strong_fibonacci (n : ℕ) : fib n < 2 ^ n := by
  hint "Strong induction on `n`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Split `n` into `0`, `1` and `m + 2` with `rcases n with _ | _ | m`."
    rcases n with _ | _ | m
    · hint (hidden := true) "`rw [fib_zero]` and then `norm_num`."
      rw [fib_zero]
      norm_num
    · hint (hidden := true) "`rw [fib_one]` and then `norm_num`."
      rw [fib_one]
      norm_num
    · hint "Use the recursion `fib_add_two`, and get the bounds for `m` and `m + 1` from `ih`:
        `have h1 := ih m (by omega)`, and similarly `h2`."
      rw [fib_add_two]
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      hint "Write the powers of two in terms of `2 ^ m` with `pow_succ` (also inside `h2`)
        and finish with `linarith`."
      hint (hidden := true) "`rw [pow_succ, pow_succ]`, `rw [pow_succ] at h2`, `linarith`."
      rw [pow_succ, pow_succ]
      rw [pow_succ] at h2
      linarith

/-!
# Conclusion

In fact $F_n$ grows like $\varphi^n$ where $\varphi = \frac{1+\sqrt5}{2} \approx 1.618$, so $2^n$
is a generous bound, but it took barely any effort to prove.
-/
