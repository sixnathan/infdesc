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

The Fibonacci numbers $0, 1, 1, 2, 3, 5, 8, \dots$ look back two steps:

$$F_0 = 0,\quad F_1 = 1,\quad F_{n+2} = F_n + F_{n+1}.$$

To split a natural number `a` into `0`, `1` and `b + 2`:

```
rcases a with _ | _ | b
```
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
  hint "The recursion looks back two steps. Which kind of induction fits?"
  hint (hidden := true) "Strong induction on `n`."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with`, then `| _ n ih =>`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Which values of `n` does the definition of `fib` treat separately?"
    hint (hidden := true) "Split `n` into `0`, `1` and `m + 2`."
    hint (hidden := true) "Try `rcases n with _ | _ | m`."
    rcases n with _ | _ | m
    · hint "What is `fib 0`?"
      hint (hidden := true) "Try `rw [fib_zero]`, then `norm_num`."
      rw [fib_zero]
      norm_num
    · hint "What is `fib 1`?"
      hint (hidden := true) "Try `rw [fib_one]`, then `norm_num`."
      rw [fib_one]
      norm_num
    · hint "Unfold `fib (m + 2)`, and collect what `ih` says about smaller numbers."
      hint (hidden := true) "Use `fib_add_two`, then `ih` at `m` and at `m + 1`."
      hint (hidden := true) "Try `rw [fib_add_two]`, then `have h1 := ih m (by omega)` and `have h2 := ih (m + 1) (by omega)`."
      rw [fib_add_two]
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      hint "Compare the powers of two in the goal with those in `h1` and `h2`."
      hint (hidden := true) "Write them all with `2 ^ m` using `pow_succ`, also in `h2`."
      hint (hidden := true) "Try `rw [pow_succ, pow_succ]`, `rw [pow_succ] at h2`, then `linarith`."
      rw [pow_succ, pow_succ]
      rw [pow_succ] at h2
      linarith

/-!
# Conclusion

$F_n$ grows like $\varphi^n$ with $\varphi = \frac{1+\sqrt5}{2} \approx 1.618$, so $2^n$ is a generous bound. A generous bound is often the easy one to prove.

# On paper
By strong induction on $n$. If $n = 0$, $F_0 = 0 < 1$; if $n = 1$, $F_1 = 1 < 2$. Otherwise $n = m + 2$, and the induction hypothesis applies to both $m$ and $m + 1$, giving $F_m < 2^m$ and $F_{m+1} < 2^{m+1}$. Then
$$F_{m+2} = F_m + F_{m+1} < 2^m + 2^{m+1} < 2^{m+1} + 2^{m+1} = 2^{m+2}.$$
-/
