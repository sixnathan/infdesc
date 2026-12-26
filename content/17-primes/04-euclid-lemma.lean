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
id: primes.euclid-lemma
title: Euclid's lemma
new_theorems: Nat.Prime.coprime_iff_not_dvd Nat.Prime.dvd_mul
disabled_theorems: Nat.Prime.dvd_mul
blocked_theorems: Nat.Prime.dvd_or_dvd Prime.dvd_or_dvd Prime.dvd_mul
goal_form: intro hp h
---

# Intro

**Euclid's lemma.** If a prime `p` divides `a * b`, then `p ∣ a` or `p ∣ b`. Two facts help:

```
Nat.Prime.coprime_iff_not_dvd hp : Nat.Coprime p n ↔ ¬ p ∣ n
Nat.Coprime.dvd_of_dvd_mul_left : Nat.Coprime k m → k ∣ m * n → k ∣ n
```
-/

/-- If $p$ is prime and $p \mid ab$ then $p \mid a$ or $p \mid b$. -/
theorem primes_euclid_lemma (p a b : ℕ) :
    Nat.Prime p → p ∣ a * b → p ∣ a ∨ p ∣ b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp h`."
  intro hp h
  hint "Either `p ∣ a` or not. One case is easy."
  hint (hidden := true) "Try `by_cases ha : p ∣ a`."
  by_cases ha : p ∣ a
  · hint (hidden := true) "Try `left`, then `exact ha`."
    left
    exact ha
  · hint "If `p` does not divide `a`, which side must hold?"
    hint (hidden := true) "Try `right`."
    right
    hint "A prime not dividing `a` is coprime to it. Then cancel."
    hint (hidden := true) "Show `Nat.Coprime p a` first."
    hint (hidden := true) "Try `have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha`."
    have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).mpr ha
    hint (hidden := true) "Try `exact Nat.Coprime.dvd_of_dvd_mul_left hc h`."
    exact Nat.Coprime.dvd_of_dvd_mul_left hc h

/-!
# Conclusion

`6` divides `2 * 3` but neither factor. A prime never does that, and this is what makes
primes special.

# On paper

If $p \mid a$ we are done, so suppose $p \nmid a$; we show $p \mid b$. The positive divisors of
$p$ are $1$ and $p$, and $p$ does not divide $a$, so $\gcd(p, a) = 1$. By Bézout's lemma there are
integers $x, y$ with $px + ay = 1$. Multiplying by $b$,
$$b = p(bx) + (ab)y.$$
Here $p$ divides $p(bx)$, and $p$ divides $ab$ by hypothesis, so $p$ divides the right-hand side.
Hence $p \mid b$.
-/
