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
goal_form: intro hn
---

# Intro

**Theorem.** Every `n ≥ 1` is a product of primes. For `n = 1` it is the empty product.

A factorisation is a list `[p₁, …, pₖ]` with product `List.prod`, and `p :: l` puts `p` in
front of `l`. Every number other than `1` has a prime factor:

```
Nat.exists_prime_and_dvd : n ≠ 1 → ∃ p, Nat.Prime p ∧ p ∣ n
```
-/

/-- Every $n \ge 1$ is a product of a list of primes. -/
theorem primes_factorisation (n : ℕ) :
    1 ≤ n → ∃ l : List ℕ, (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint "Split off one prime factor of `n` and factorise the smaller rest."
  hint (hidden := true) "That is strong induction on `n`."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with | _ n ih => …`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Which `n` has no prime factor?"
    hint (hidden := true) "Treat `n = 1` separately."
    hint (hidden := true) "Try `by_cases h1 : n = 1`."
    by_cases h1 : n = 1
    · hint "Which list of primes has product `1`?"
      hint (hidden := true) "The empty list `[]`."
      hint (hidden := true) "Try `use []` and `constructor`. Then `intro p hp`, `exact absurd hp List.not_mem_nil`, and `rw [List.prod_nil, h1]`."
      use []
      constructor
      · intro p hp
        exact absurd hp List.not_mem_nil
      · rw [List.prod_nil, h1]
    · hint "`n ≠ 1`. What does that give you?"
      hint (hidden := true) "A prime factor `p` of `n`, with `n = p * k`."
      hint (hidden := true) "Try `obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1`."
      obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
      hint "Factorise `k`. What does the induction hypothesis need?"
      hint (hidden := true) "It needs `k < p * k` and `1 ≤ k`."
      hint (hidden := true) "Try `have hk : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hk; · linarith; · exact hk`, then `have hp2 := hp.two_le` and `have hlt : k < p * k := by nlinarith`."
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · linarith
        · exact hk
      have hp2 := hp.two_le
      have hlt : k < p * k := by nlinarith
      obtain ⟨l, hl, hprod⟩ := ih k hlt hk
      hint "`l` factorises `k`. How do you factorise `p * k`?"
      hint (hidden := true) "Put `p` in front. Try `use p :: l`."
      use p :: l
      constructor
      · hint "A member of `p :: l` is `p` or a member of `l`."
        hint (hidden := true) "Try `intro q hq`, then `rcases List.mem_cons.mp hq with rfl | hq`."
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hl q hq
      · hint (hidden := true) "Try `rw [List.prod_cons, hprod]`."
        rw [List.prod_cons, hprod]

/-!
# Conclusion

Up to order, the factorisation is also unique. This is the *Fundamental Theorem of
Arithmetic*, and the next level proves its key step.

# On paper

We use strong induction on $n \ge 1$. If $n = 1$, it is the empty product of primes.

If $n > 1$, then $n$ has a prime divisor $p$; write $n = pk$. Here $k \ge 1$, since $k = 0$ would
give $n = 0$, and $k < pk = n$ because $p \ge 2$. By the induction hypothesis $k = q_1 \cdots q_r$
for some primes $q_1, \ldots, q_r$. Then $n = p q_1 \cdots q_r$ is a product of primes.
-/
