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
id: primes.prime-mem
title: Towards uniqueness
new_theorems: Nat.prime_dvd_prime_iff_eq List.mem_cons_self List.mem_cons_of_mem
blocked_theorems: Prime.dvd_prod_iff
goal_form: intro hp l hl h
---

# Intro

Why is factorisation unique? A prime dividing a product of primes is one of them, so it appears
in every factorisation of a number it divides. Cancel it and repeat. Lists support induction just
like numbers:

```
induction xs with
| nil => …
| cons x xs hxs => …
```
-/

/-- If a prime $p$ divides a product of primes, then $p$ is one of them. -/
theorem primes_prime_mem (p : ℕ) :
    Nat.Prime p → ∀ (l : List ℕ), (∀ q ∈ l, Nat.Prime q) → p ∣ l.prod → p ∈ l := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp l hl h`."
  intro hp l hl h
  hint "Lists are built one entry at a time, like natural numbers."
  hint (hidden := true) "Induct on the list `l`."
  hint (hidden := true) "Try `induction l with | nil => … | cons q l ih => …`."
  induction l with
  | nil =>
    hint "What is the product of the empty list?"
    hint (hidden := true) "It is `1`, and no prime divides `1`."
    hint (hidden := true) "Try `rw [List.prod_nil] at h`, `have h1 := Nat.dvd_one.mp h`, `have h2 := hp.two_le` and `omega`."
    rw [List.prod_nil] at h
    have h1 := Nat.dvd_one.mp h
    have h2 := hp.two_le
    omega
  | cons q l ih =>
    hint "`p` divides a product of two things. Which lemma applies?"
    hint (hidden := true) "Write it as `q * l.prod`, then use Euclid's lemma."
    hint (hidden := true) "Try `rw [List.prod_cons] at h`, then `rcases (Nat.Prime.dvd_mul hp).mp h with hq | hl'`."
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with hq | hl'
    · hint "When does one prime divide another?"
      hint (hidden := true) "`q` is prime, so `p ∣ q` means `p = q`."
      hint (hidden := true) "Try `have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hq`, then `rw [hpq]` and `exact List.mem_cons_self`."
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hq
      rw [hpq]
      exact List.mem_cons_self
    · hint "`p` divides `l.prod`. Which hypothesis handles that?"
      hint (hidden := true) "The induction hypothesis, once every member of `l` is prime."
      hint (hidden := true) "Try `apply List.mem_cons_of_mem`, then `exact ih (fun r hr => hl r (List.mem_cons_of_mem q hr)) hl'`."
      apply List.mem_cons_of_mem
      exact ih (fun r hr => hl r (List.mem_cons_of_mem q hr)) hl'

/-!
# On paper

We use induction on the length of the list. For the empty list the product is $1$, and $p \mid 1$
is impossible since $p \ge 2$.

Now let the list be $q, q_1, \ldots, q_r$, with all entries prime, and suppose
$p \mid q \cdot (q_1 \cdots q_r)$. By Euclid's lemma, $p \mid q$ or $p \mid q_1 \cdots q_r$. If
$p \mid q$, then since $q$ is prime and $p \ne 1$, $p = q$, which is in the list. Otherwise, by the
induction hypothesis, $p$ is one of $q_1, \ldots, q_r$. Either way $p$ is in the list.
-/
