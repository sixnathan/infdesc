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
id: primes.euclid-property
title: Irreducible versus prime
new_theorems: Nat.eq_of_mul_eq_mul_right
blocked_theorems: Nat.prime_iff
goal_form: intro hp h
---

# Intro

The book separates two ideas. `p` is *irreducible* if its only divisors are trivial; that is
Lean's `Nat.Prime`. `p` is *prime* if `p ∣ a * b` forces `p ∣ a` or `p ∣ b`. Euclid's lemma
says irreducible implies prime. Here is the converse, with a new cancellation law:

```
Nat.eq_of_mul_eq_mul_right : 0 < m → n * m = k * m → n = k
```
-/

/-- If $p \ge 2$ and $p \mid ab \Rightarrow p \mid a \lor p \mid b$ for all $a, b$, then $p$ is prime (irreducible). -/
theorem primes_euclid_property (p : ℕ) :
    2 ≤ p → (∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b) → Nat.Prime p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp h`."
  intro hp h
  hint "Which characterisation of `Nat.Prime` talks about all divisors?"
  hint (hidden := true) "Rewrite with `Nat.prime_def`, then dispose of `2 ≤ p`."
  hint (hidden := true) "Try `rw [Nat.prime_def]`, then `refine ⟨hp, ?_⟩`."
  rw [Nat.prime_def]
  refine ⟨hp, ?_⟩
  hint "Take a divisor `m` of `p` and unpack it."
  hint (hidden := true) "Try `rintro m ⟨k, hk⟩`."
  rintro m ⟨k, hk⟩
  hint "`p = m * k`. Where can Euclid's property `h` help?"
  hint (hidden := true) "Apply `h` to `m * k`. `rw [← hk]` proves `p ∣ m * k`."
  hint (hidden := true) "Try `have hmk : p ∣ m * k := by rw [← hk]`, then `rcases h m k hmk with hm | hk'`."
  have hmk : p ∣ m * k := by rw [← hk]
  rcases h m k hmk with hm | hk'
  · hint "`p ∣ m`, and `m ∣ p` too. What follows?"
    hint (hidden := true) "They are equal, by `dvd_antisymm`."
    hint (hidden := true) "Try `right`, then `exact dvd_antisymm ⟨k, hk⟩ hm`."
    right
    exact dvd_antisymm ⟨k, hk⟩ hm
  · hint "Argue as in the other case, but about `k`."
    hint (hidden := true) "Show `k = p`. Then `hk` says `p = m * p`."
    hint (hidden := true) "Try `have hkp : k = p := dvd_antisymm ⟨m, by rw [hk]; ring⟩ hk'`."
    have hkp : k = p := dvd_antisymm ⟨m, by rw [hk]; ring⟩ hk'
    left
    rw [hkp] at hk
    hint "From `p = m * p`, what can you cancel?"
    hint (hidden := true) "`p > 0`, so cancel it."
    hint (hidden := true) "Try `have h1 : m * p = 1 * p := by linarith`, then `exact Nat.eq_of_mul_eq_mul_right (by omega) h1`."
    have h1 : m * p = 1 * p := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1

/-!
# Conclusion

On ℕ the two words agree, and Mathlib records it as `Nat.prime_iff`. In other number
systems they can differ, which is why the book keeps both.

# On paper

Since $p \ge 2$, it remains to show that every divisor $m$ of $p$ is $1$ or $p$. Write $p = mk$.
Then $p \mid mk$, so by hypothesis $p \mid m$ or $p \mid k$.

If $p \mid m$: also $m \mid p$, and natural numbers dividing each other are equal, so $m = p$.

If $p \mid k$: also $k \mid p$ (as $p = mk$), so $k = p$. Then $p = mp$, and since $p > 0$ we may
cancel to get $m = 1$.

So the only divisors of $p$ are $1$ and $p$, and $p$ is prime.
-/
