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
tags: sets integers
---
-/

/-- Let $S \subseteq \mathbb{Z}$ be nonempty, and suppose $a - b \in S$ for all $a, b \in S$. Then there is $d \in \mathbb{Z}$ such that $S$ is exactly the set of multiples of $d$. -/
theorem gym_var2_closed_under_differences (S : Set ℤ) (hne : S.Nonempty)
    (hsub : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) : ∃ d : ℤ, ∀ n, n ∈ S ↔ d ∣ n := by
  hint (hidden := true) "Which element of S should d be? Is there always such an element?"
  hint (hidden := true) "S contains 0, and -a and a + b for all a, b in S. Either S = {0}, or S has a least positive element d."
  hint (hidden := true) "If d, n ∈ S then every n - qd is in S (induction on q), in particular the remainder of n modulo d. It is smaller than d."
  hint (hidden := true) "Try `by_cases hp : ∃ m : ℕ, 0 < m ∧ (m : ℤ) ∈ S`. The least one is `sInf {m : ℕ | 0 < m ∧ (m : ℤ) ∈ S}`, with `Nat.sInf_mem` and `Nat.sInf_le`."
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
  by_cases hp : ∃ m : ℕ, 0 < m ∧ (m : ℤ) ∈ S
  · obtain ⟨d, ⟨hd0, hdS⟩, hmin⟩ : ∃ d : ℕ, (0 < d ∧ (d : ℤ) ∈ S) ∧
        ∀ m : ℕ, 0 < m → (m : ℤ) ∈ S → d ≤ m :=
      ⟨sInf {m : ℕ | 0 < m ∧ (m : ℤ) ∈ S}, Nat.sInf_mem hp, fun m h1 h2 => Nat.sInf_le ⟨h1, h2⟩⟩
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
      have h4 := hmin (n % d).toNat (by omega) (by rw [Int.toNat_of_nonneg h1]; exact h3)
      omega
    · rintro ⟨q, rfl⟩
      exact hmul q
  · push Not at hp
    refine ⟨0, fun n => ⟨fun hn => ?_, ?_⟩⟩
    · rw [zero_dvd_iff]
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with h | h
      · exact hp (-n).toNat (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hneg n hn)
      · exact hp n.toNat (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hn)
    · intro hn
      rw [zero_dvd_iff.mp hn]
      exact h0

/-!
# Conclusion
Two generators became an arbitrary set; the only thing that matters is being closed under subtraction. New here: the least positive element may not exist, and then $d = 0$.

# On paper
Pick $s \in S$. Then $0 = s - s \in S$; for $a \in S$, $-a = 0 - a \in S$; and for $a, b \in S$, $a + b = a - (-b) \in S$. By induction $qa \in S$ for $a \in S$ and $q \in \mathbb{N}$, and then for all $q \in \mathbb{Z}$.

*Case 1: $S$ has no positive element.* Then it has no negative element $n$ either, since $-n \in S$ would be positive. So $S = \{0\}$, the set of multiples of $d = 0$.

*Case 2: $S$ has a positive element.* Let $d$ be the least one. All multiples of $d$ are in $S$. Conversely let $n \in S$ and write $n = qd + r$ with $0 \le r < d$. Then $r = n - qd \in S$. As $r < d$ and $d$ is the least positive element, $r$ is not positive, so $r = 0$ and $d \mid n$. So $S$ is exactly the set of multiples of $d$.
-/
