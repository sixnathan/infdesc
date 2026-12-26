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
id: gym-var-2.returning
title: Times of return
difficulty: 3
family: Combining two numbers
tags: iteration divisibility
blocked_theorems: Function.isPeriodicPt_iff_minimalPeriod_dvd Function.IsPeriodicPt.minimalPeriod_dvd Function.IsPeriodicPt.gcd
needs: functions strong-induction division
---

# Intro

`T^[n]` is $T$ applied $n$ times. `Function.iterate_add_apply` says $T^{m+n}(x) = T^m(T^n(x))$.
-/

/-- Let $T : X \to X$ be any function on any set, and $x \in X$. Then there is $d \in \mathbb{N}$ such that, for all $n \in \mathbb{N}$, $T^n(x) = x$ if and only if $d \mid n$. -/
theorem gym_var2_returning {X : Type*} (T : X → X) (x : X) :
    ∃ d : ℕ, ∀ n : ℕ, T^[n] x = x ↔ d ∣ n := by
  hint (hidden := true) "What should d be when x never comes back? And when it does?"
  hint (hidden := true) "T need not be invertible, so you can't run it backwards. But if T^d(x) = x and n = r + dq, what is T^n(x) in terms of r?"
  hint (hidden := true) "Take d to be the first positive time of return, and d = 0 if there is none. Then T^n(x) = T^r(x), where r is the remainder of n modulo d."
  hint (hidden := true) "Try `by_cases hp : ∃ m, 0 < m ∧ T^[m] x = x`. In the first case the least such m is `sInf {m | 0 < m ∧ T^[m] x = x}`; see `Nat.sInf_mem` and `Nat.sInf_le`."
  by_cases hp : ∃ m, 0 < m ∧ T^[m] x = x
  · obtain ⟨d, ⟨hd0, hd⟩, hmin⟩ : ∃ d, (0 < d ∧ T^[d] x = x) ∧ ∀ m, 0 < m → T^[m] x = x → d ≤ m :=
      ⟨sInf {m | 0 < m ∧ T^[m] x = x}, Nat.sInf_mem hp, fun m h1 h2 => Nat.sInf_le ⟨h1, h2⟩⟩
    have hmul : ∀ q, T^[d * q] x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [mul_add, mul_one, Function.iterate_add_apply, hd, ih]
    refine ⟨d, fun n => ⟨fun hn => ?_, ?_⟩⟩
    · rw [← Nat.mod_add_div n d, Function.iterate_add_apply, hmul] at hn
      apply Nat.dvd_of_mod_eq_zero
      by_contra hr
      have h1 := hmin (n % d) (by omega) hn
      have h2 := Nat.mod_lt n hd0
      omega
    · rintro ⟨q, rfl⟩
      exact hmul q
  · push Not at hp
    refine ⟨0, fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
    · by_contra h0
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd (by rw [h]) h0
        · exact h
      exact hp n hn0 hn
    · rw [Nat.eq_zero_of_zero_dvd hn]
      rfl

/-!
# Conclusion
Nothing but a function and a point is left. The times of return live in $\mathbb{N}$ and $T$ has no inverse, yet differences of return times still behave: write $n = r + dq$ and do the $dq$ steps *first*. The colouring problem is the case where $T$ shifts a pattern.

# On paper
*Case 1: $T^n(x) \neq x$ for all $n > 0$.* Take $d = 0$. Since $T^0(x) = x$, we have $T^n(x) = x$ iff $n = 0$ iff $0 \mid n$.

*Case 2: some $n > 0$ has $T^n(x) = x$.* Let $d$ be the least such $n$. By induction on $q$, $T^{dq}(x) = x$: indeed $T^{d(q+1)}(x) = T^{dq}(T^d(x)) = T^{dq}(x) = x$. This proves "if".

For "only if", let $T^n(x) = x$ and write $n = r + dq$ with $0 \le r < d$. Then
$$x = T^n(x) = T^r(T^{dq}(x)) = T^r(x).$$
If $r > 0$, this contradicts the choice of $d$ as the least positive time of return. So $r = 0$ and $d \mid n$.
-/
