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
id: primes.prime-dvd-pow
title: Primes and powers
new_theorems: pow_zero Nat.Prime.dvd_of_dvd_pow
disabled_theorems: Nat.Prime.dvd_of_dvd_pow
blocked_theorems: Prime.dvd_of_dvd_pow
goal_form: intro hp h
---

# Intro

`pow_succ a n : a ^ (n + 1) = a ^ n * a` exposes one factor at a time. Euclid's lemma is now in
your inventory:

```
Nat.Prime.dvd_mul hp : p ∣ m * n ↔ p ∣ m ∨ p ∣ n
```
-/

/-- If $p$ is prime and $p \mid a^n$ then $p \mid a$. -/
theorem primes_prime_dvd_pow (p a n : ℕ) :
    Nat.Prime p → p ∣ a ^ n → p ∣ a := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp h`."
  intro hp h
  hint "Which lemma peels one factor off `a ^ n` at a time?"
  hint (hidden := true) "Euclid's lemma, once per factor. Induct on `n`."
  hint (hidden := true) "Try `induction n with | zero => … | succ n ih => …`."
  induction n with
  | zero =>
    hint "What is `a ^ 0`? Can a prime divide it?"
    hint (hidden := true) "`h` says `p ∣ 1`, impossible for a prime."
    hint (hidden := true) "Try `rw [pow_zero] at h`, `have h1 := Nat.dvd_one.mp h`, `have h2 := hp.two_le` and `omega`."
    rw [pow_zero] at h
    have h1 := Nat.dvd_one.mp h
    have h2 := hp.two_le
    omega
  | succ n ih =>
    hint "Make the last factor of `a ^ (n + 1)` visible."
    hint (hidden := true) "Write it as `a ^ n * a`, then use Euclid's lemma."
    hint (hidden := true) "Try `rw [pow_succ] at h`, then `rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'`."
    rw [pow_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · exact ih h'
    · exact h'

/-!
# Conclusion

This is `Nat.Prime.dvd_of_dvd_pow`. Since `3` does not divide `2`, no power of `2` is a
multiple of `3`.

# On paper

We use induction on $n$. If $n = 0$, the hypothesis says $p \mid a^0 = 1$, so $p = 1$, which is
impossible since $p \ge 2$.

Now suppose the claim holds for $n$, and let $p \mid a^{n+1} = a^n \cdot a$. By Euclid's lemma,
$p \mid a^n$ or $p \mid a$. In the first case the induction hypothesis gives $p \mid a$; in the
second we are done.
-/
