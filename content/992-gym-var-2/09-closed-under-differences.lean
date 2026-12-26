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
id: gym-var-2.closed-under-differences
title: Closed under subtraction
difficulty: 3
family: Combining two numbers
tags: divisibility sets integers
needs: division strong-induction sets
goal_form: intro hwo S hne hsub
---
-/

/-- Let $S \subseteq \mathbb{Z}$ be nonempty, and suppose $a - b \in S$ for all $a, b \in S$. Then there is $d \in \mathbb{Z}$ such that $S$ is exactly the set of multiples of $d$. The well-ordering principle is the hypothesis `hwo`. -/
theorem gym_var2_closed_under_differences :
    (∀ T : Set ℕ, (∃ n, n ∈ T) → ∃ m ∈ T, ∀ k ∈ T, m ≤ k) → ∀ (S : Set ℤ), S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) → ∃ d : ℤ, ∀ n, n ∈ S ↔ d ∣ n := by
  hint (hidden := true) "Try `intro hwo S hne hsub`."
  intro hwo S hne hsub
  hint (hidden := true) "Which element of S should d be? Is there always such an element? Useful: `Int.eq_nat_or_neg a : ∃ n : ℕ, a = n ∨ a = -n`, and for division with remainder `Int.emod_nonneg n (h : d ≠ 0) : 0 ≤ n % d`, `Int.emod_lt_of_pos n (h : 0 < d) : n % d < d`, `Int.emod_add_mul_ediv n d : n % d + d * (n / d) = n`, `Int.dvd_of_emod_eq_zero : n % d = 0 → d ∣ n`."
  hint (hidden := true) "S contains 0, and -a and a + b for all a, b in S. Either S = {0}, or S has a least positive element d."
  hint (hidden := true) "If d, n ∈ S then every n - qd is in S (induction on q), in particular the remainder of n modulo d. It is smaller than d."
  hint (hidden := true) "After `0 ∈ S`, `-a ∈ S` and `a + b ∈ S`, try `by_cases hp : ∃ m : ℕ, m ∈ {m : ℕ | 0 < m ∧ (m : ℤ) ∈ S}`, and in the first case `obtain ⟨d, ⟨hd0, hdS⟩, hmin⟩ := hwo {m : ℕ | 0 < m ∧ (m : ℤ) ∈ S} hp`."
  obtain ⟨s, hs⟩ := hne
  have h0 : (0 : ℤ) ∈ S := by
    have := hsub s hs s hs
    rw [sub_self] at this
    exact this
  have hneg : ∀ a ∈ S, -a ∈ S := by
    intro a ha
    have := hsub 0 h0 a ha
    rw [zero_sub] at this
    exact this
  have hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    intro a ha b hb
    have := hsub a ha (-b) (hneg b hb)
    rw [sub_neg_eq_add] at this
    exact this
  by_cases hp : ∃ m : ℕ, m ∈ {m : ℕ | 0 < m ∧ (m : ℤ) ∈ S}
  · obtain ⟨d, ⟨hd0, hdS⟩, hmin⟩ := hwo {m : ℕ | 0 < m ∧ (m : ℤ) ∈ S} hp
    have hnat : ∀ q : ℕ, (d : ℤ) * q ∈ S := by
      intro q
      induction q with
      | zero => rw [Nat.cast_zero, mul_zero]; exact h0
      | succ q ih =>
        rw [show (d : ℤ) * ((q + 1 : ℕ) : ℤ) = d * q + d by push_cast; ring]
        exact hadd _ ih _ hdS
    have hmul : ∀ q : ℤ, (d : ℤ) * q ∈ S := by
      intro q
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
      · exact hnat n
      · rw [mul_neg]
        exact hneg _ (hnat n)
    refine ⟨d, fun n => ⟨fun hn => ?_, ?_⟩⟩
    · have h1 := Int.emod_nonneg n (by omega : (d : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < d)
      have h3 : n % d ∈ S := by
        rw [show n % d = n - d * (n / d) by linarith [Int.emod_add_mul_ediv n d]]
        exact hsub n hn _ (hmul _)
      apply Int.dvd_of_emod_eq_zero
      by_contra hr
      obtain ⟨r, hr' | hr'⟩ := Int.eq_nat_or_neg (n % d)
      · rw [hr'] at h3 h2 hr
        have h4 := hmin r ⟨by omega, h3⟩
        omega
      · omega
    · rintro ⟨q, rfl⟩
      exact hmul q
  · push Not at hp
    refine ⟨0, fun n => ⟨fun hn => ?_, ?_⟩⟩
    · have hn0 : n = 0 := by
        by_contra hn0
        obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
        · exact hp k ⟨by omega, hn⟩
        · have hk := hneg _ hn
          rw [neg_neg] at hk
          exact hp k ⟨by omega, hk⟩
      use 0
      rw [hn0, mul_zero]
    · rintro ⟨q, rfl⟩
      rw [zero_mul]
      exact h0

/-!
# Conclusion
Two generators became an arbitrary set; the only thing that matters is being closed under subtraction. New here: the least positive element may not exist, and then $d = 0$.

# On paper
Pick $s \in S$. Then $0 = s - s \in S$; for $a \in S$, $-a = 0 - a \in S$; and for $a, b \in S$, $a + b = a - (-b) \in S$. By induction $qa \in S$ for $a \in S$ and $q \in \mathbb{N}$, and then for all $q \in \mathbb{Z}$.

*Case 1: $S$ has no positive element.* Then it has no negative element $n$ either, since $-n \in S$ would be positive. So $S = \{0\}$, the set of multiples of $d = 0$.

*Case 2: $S$ has a positive element.* Let $d$ be the least one. All multiples of $d$ are in $S$. Conversely let $n \in S$ and write $n = qd + r$ with $0 \le r < d$. Then $r = n - qd \in S$. As $r < d$ and $d$ is the least positive element, $r$ is not positive, so $r = 0$ and $d \mid n$. So $S$ is exactly the set of multiples of $d$.
-/
