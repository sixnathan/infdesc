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
---

# Intro

The book distinguishes two ideas:

- `p` is **irreducible** if its only divisors are the trivial ones (that is Lean's
  `Nat.Prime`);
- `p` is **prime** if whenever `p ∣ a * b`, then `p ∣ a` or `p ∣ b`.

Euclid's lemma says irreducible implies prime. Now prove the converse: a number `p ≥ 2` with
Euclid's property has no nontrivial divisors.

A new cancellation law: `Nat.eq_of_mul_eq_mul_right : 0 < m → n * m = k * m → n = k`.
-/

/-- If $p \ge 2$ and $p \mid ab \Rightarrow p \mid a \lor p \mid b$ for all $a, b$, then $p$ is
prime (irreducible). -/
theorem primes_euclid_property (p : ℕ) (hp : 2 ≤ p)
    (h : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b) : Nat.Prime p := by
  hint "Which characterisation of `Nat.Prime` talks about all divisors of `p`?"
  hint (hidden := true) "Rewrite with `Nat.prime_def : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p`
    and dispose of `2 ≤ p`."
  hint (hidden := true) "`rw [Nat.prime_def]`, then `refine ⟨hp, ?_⟩`."
  rw [Nat.prime_def]
  refine ⟨hp, ?_⟩
  hint "Take a divisor `m` of `p`, and unpack the divisibility."
  hint (hidden := true) "`rintro m ⟨k, hk⟩` gives `hk : p = m * k`."
  rintro m ⟨k, hk⟩
  hint "`p = m * k`. Where can you use Euclid's property `h`?"
  hint (hidden := true) "Apply `h` to `m * k`. You need `p ∣ m * k`; since `m * k = p`,
  `rw [← hk]` turns that into `p ∣ p`."
  hint (hidden := true) "`have hmk : p ∣ m * k := by rw [← hk]`, then
  `rcases h m k hmk with hm | hk'`."
  have hmk : p ∣ m * k := by rw [← hk]
  rcases h m k hmk with hm | hk'
  · hint "`p ∣ m`, and `m ∣ p` too. What follows?"
    hint (hidden := true) "`m ∣ p` (witness `k`) and `p ∣ m`, so they are equal by
      `dvd_antisymm`."
    hint (hidden := true) "`right`, then `exact dvd_antisymm ⟨k, hk⟩ hm`."
    right
    exact dvd_antisymm ⟨k, hk⟩ hm
  · hint "Argue as in the other case, but about `k`."
    hint (hidden := true) "First show `k = p`, just like in the other case. Then `hk` says
      `p = m * p`."
    hint (hidden := true) "`have hkp : k = p := dvd_antisymm ⟨m, by rw [hk]; ring⟩ hk'`."
    have hkp : k = p := dvd_antisymm ⟨m, by rw [hk]; ring⟩ hk'
    left
    rw [hkp] at hk
    hint "From `p = m * p`, what can you cancel?"
    hint (hidden := true) "`p > 0`, so cancel it with `Nat.eq_of_mul_eq_mul_right`."
    hint (hidden := true) "`have h1 : m * p = 1 * p := by linarith`, then
    `exact Nat.eq_of_mul_eq_mul_right (by omega) h1`."
    have h1 : m * p = 1 * p := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1

/-!
# Conclusion

So for natural numbers `≥ 2`, "irreducible" and "prime" mean the same thing. (In more exotic
number systems they can differ, which is why the book keeps the two words apart.) Mathlib
records the equivalence as `Nat.prime_iff : Nat.Prime p ↔ Prime p`.
-/
