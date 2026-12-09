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
---

# Intro

Why is prime factorisation unique? Suppose a prime `p` divides a product of primes
`q₁ * q₂ * ⋯ * qₖ`. By Euclid's lemma `p` divides some `qᵢ`, and since `qᵢ` is prime, `p = qᵢ`.
So `p` appears in every factorisation of a number it divides; cancel it from both sides and
repeat.

Prove the key step by induction on the list. Useful:

- `Nat.prime_dvd_prime_iff_eq hp hq : p ∣ q ↔ p = q` for primes `p`, `q`;
- `List.mem_cons_of_mem a : b ∈ l → b ∈ a :: l`.

(`induction l with | nil => … | cons q l ih => …` works for lists just as for numbers: the
empty list, then a list `q :: l` assuming the result for `l`.)
-/

/-- If a prime $p$ divides a product of primes, then $p$ is one of them. -/
theorem primes_prime_mem (p : ℕ) (hp : Nat.Prime p) (l : List ℕ) (hl : ∀ q ∈ l, Nat.Prime q)
    (h : p ∣ l.prod) : p ∈ l := by
  hint "Induction on the list `l`."
  induction l with
  | nil =>
    hint "The empty product is `1`, and no prime divides `1`."
    hint (hidden := true) "`rw [List.prod_nil] at h`, `have h1 := Nat.dvd_one.mp h`,
    `have h2 := hp.two_le`, `omega`."
    rw [List.prod_nil] at h
    have h1 := Nat.dvd_one.mp h
    have h2 := hp.two_le
    omega
  | cons q l ih =>
    hint "Rewrite the product as `q * l.prod` and use Euclid's lemma."
    hint (hidden := true) "`rw [List.prod_cons] at h`, then
    `rcases (Nat.Prime.dvd_mul hp).mp h with hq | hl'`."
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with hq | hl'
    · hint "`q` is prime, so `p ∣ q` means `p = q`."
      hint (hidden := true) "`have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hq`,
      then `rw [hpq]` and `exact List.mem_cons_self`."
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hl q List.mem_cons_self)).mp hq
      rw [hpq]
      exact List.mem_cons_self
    · hint "Use the induction hypothesis; you must show every member of `l` is prime."
      hint (hidden := true) "`apply List.mem_cons_of_mem`, then
      `exact ih (fun r hr => hl r (List.mem_cons_of_mem q hr)) hl'`."
      apply List.mem_cons_of_mem
      exact ih (fun r hr => hl r (List.mem_cons_of_mem q hr)) hl'

/-!
# Conclusion

With this lemma, uniqueness of factorisation follows by another induction: cancel a common
prime from two factorisations and continue with shorter lists.
-/
