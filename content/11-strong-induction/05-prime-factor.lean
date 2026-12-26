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
id: strong-induction.prime-factor
title: Every number has a prime factor
new_theorems: Nat.exists_dvd_of_not_prime2 dvd_trans
new_definitions: Nat.Prime
blocked_theorems: Nat.minFac_prime Nat.minFac_dvd
goal_form: intro hn
---

# Intro

Strong induction shines when the smaller case is not a fixed distance back. Two new facts:

```
Nat.exists_dvd_of_not_prime2 : 2 ≤ n → ¬ Nat.Prime n → ∃ m, m ∣ n ∧ 2 ≤ m ∧ m < n
dvd_trans : a ∣ b → b ∣ c → a ∣ c
```

Type `\mid` for ∣.
-/

/-- Every natural number $n \geq 2$ is divisible by some prime. -/
theorem strong_prime_factor (n : ℕ) :
    2 ≤ n → ∃ p, Nat.Prime p ∧ p ∣ n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint "The smaller number you need isn't `n - 1`. Which induction fits?"
  hint (hidden := true) "Strong induction on `n`."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with`, then `| _ n ih =>`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "What if `n` is itself prime?"
    hint (hidden := true) "Split on whether `n` is prime."
    hint (hidden := true) "Try `by_cases hp : Nat.Prime n`."
    by_cases hp : Nat.Prime n
    · hint "A prime is its own prime factor."
      hint (hidden := true) "Try `use n`."
      use n
    · hint "A number `n ≥ 2` that isn't prime has a smaller divisor."
      hint (hidden := true) "`Nat.exists_dvd_of_not_prime2` gives a divisor `m` with `2 ≤ m < n`."
      hint (hidden := true) "Try `obtain ⟨m, hmn, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp`."
      obtain ⟨m, hmn, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
      hint "`m` is smaller than `n`."
      hint (hidden := true) "Apply `ih` to `m`."
      hint (hidden := true) "Try `obtain ⟨p, hp, hpm⟩ := ih m hmlt hm2`."
      obtain ⟨p, hp, hpm⟩ := ih m hmlt hm2
      hint "You have `p ∣ m` and `m ∣ n`."
      hint (hidden := true) "`dvd_trans` chains the two divisibilities."
      hint (hidden := true) "Try `use p`, then `exact ⟨hp, dvd_trans hpm hmn⟩`."
      use p
      exact ⟨hp, dvd_trans hpm hmn⟩

/-!
# Conclusion

Repeating the argument on `n / p` shows that every `n ≥ 2` is a product of primes. The Primes world proves it.

# On paper
By strong induction on $n \ge 2$. If $n$ is prime, then $n$ is a prime dividing $n$. If not, then, since $n \ge 2$, it has a divisor $m$ with $2 \le m < n$. By the induction hypothesis some prime $p$ divides $m$. Since $p \mid m$ and $m \mid n$, divisibility is transitive and $p \mid n$.
-/
