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
id: primes.factorisation
title: Prime factorisation
new_definitions: List.prod
new_theorems: Nat.exists_prime_and_dvd List.prod_nil List.prod_cons List.mem_cons List.not_mem_nil
blocked_theorems: Nat.prod_primeFactorsList Nat.prime_of_mem_primeFactorsList
---

# Intro

**Existence of prime factorisations**: every `n ≥ 1` is a product of primes. (For `n = 1` it is
the empty product.)

We record a factorisation as a *list* of primes `[p₁, p₂, …, pₖ]`, whose product
`List.prod` is `p₁ * p₂ * ⋯ * pₖ`. The list `p :: l` has first entry `p` followed by `l`.

- `List.prod_nil : [].prod = 1` and `List.prod_cons : (a :: l).prod = a * l.prod`;
- `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`, and `List.not_mem_nil : a ∉ []`.

- `Nat.exists_prime_and_dvd : n ≠ 1 → ∃ p, Nat.Prime p ∧ p ∣ n`: every number other than `1`
  has a prime factor. (You proved the case `n ≥ 2` by strong induction in the Strong
  induction world.)
-/

/-- Every $n \ge 1$ is a product of a list of primes. -/
theorem primes_factorisation (n : ℕ) (hn : 1 ≤ n) :
    ∃ l : List ℕ, (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n := by
  hint "Split off one prime factor of `n`, and factorise what is left, which is smaller."
  hint (hidden := true) "That is strong induction on `n`."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with | _ n ih => …`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Which `n` has no prime factor?"
    hint (hidden := true) "Treat `n = 1` separately."
    hint (hidden := true) "Try `by_cases h1 : n = 1`."
    by_cases h1 : n = 1
    · hint "Which list of primes has product `1`?"
      hint (hidden := true) "Use the empty list `[]`."
      hint (hidden := true) "`use []`, then `constructor`; for the first part `intro p hp` and
      `exact absurd hp List.not_mem_nil`; for the second `rw [List.prod_nil, h1]`."
      use []
      constructor
      · intro p hp
        exact absurd hp List.not_mem_nil
      · rw [List.prod_nil, h1]
    · hint "`n ≠ 1`. What does that give you?"
      hint (hidden := true) "Pick a prime factor `p` of `n` with `Nat.exists_prime_and_dvd`, and
        write `n = p * k`."
      hint (hidden := true) "`obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1`."
      obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      hint "You want to factorise `k`. What does the induction hypothesis need?"
      hint (hidden := true) "To use the induction hypothesis on `k` you need `k < p * k` and
        `1 ≤ k`."
      hint (hidden := true) "`have hk : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hk; · linarith; · exact hk`,
      then `have hp2 := hp.two_le` and `have hlt : k < p * k := by nlinarith`."
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · linarith
        · exact hk
      have hp2 := hp.two_le
      have hlt : k < p * k := by nlinarith
      obtain ⟨l, hl, hprod⟩ := ih k hlt hk
      hint "You have a factorisation `l` of `k`. How do you get one of `p * k`?"
      hint (hidden := true) "Put `p` in front of `l`: `use p :: l`."
      use p :: l
      constructor
      · hint "A member of `p :: l` is `p` or a member of `l`."
        hint (hidden := true) "`intro q hq`, then `rcases List.mem_cons.mp hq with rfl | hq`."
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hl q hq
      · hint (hidden := true) "`rw [List.prod_cons, hprod]`."
        rw [List.prod_cons, hprod]

/-!
# Conclusion

The factorisation is also **unique** up to the order of the factors: the Fundamental
Theorem of Arithmetic. The key step of the uniqueness proof is the next level.
-/
