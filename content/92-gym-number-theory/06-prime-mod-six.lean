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
id: gym-number-theory.prime-mod-six
title: "Primes modulo six"
difficulty: 2
tags: primes modular
needs: primes
goal_form: intro hp h5
---
-/

/-- Every prime $p \ge 5$ satisfies $p \equiv 1$ or $p \equiv 5 \pmod 6$. -/
theorem gym_nt_prime_mod_six (p : ℕ) :
    p.Prime → 5 ≤ p → p % 6 = 1 ∨ p % 6 = 5 := by
  hint (hidden := true) "Try `intro hp h5`."
  intro hp h5
  hint (hidden := true) "A prime $p \\ge 5$ is divisible by neither $2$ nor $3$. The other four remainders force one of these."
  hint (hidden := true) "If $2 \\mid p$ then $2 = 1$ or $2 = p$ (`hp.eq_one_or_self_of_dvd`); both contradict $p \\ge 5$."
  hint (hidden := true) "Try `have h2 : ¬ 2 ∣ p := by intro h; rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega`."
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  omega

/-!
# On paper
The only divisors of $p$ are $1$ and $p$. Since $p \ge 5$, neither $2$ nor $3$ is one of them, so
$2 \nmid p$ and $3 \nmid p$. Write $p = 6q + r$ with $0 \le r < 6$. If $r \in \{0, 2, 4\}$ then $2 \mid p$, and
if $r = 3$ then $3 \mid p$. Hence $r = 1$ or $r = 5$.
-/
