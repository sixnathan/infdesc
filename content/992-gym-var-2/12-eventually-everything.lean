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
id: gym-var-2.eventually-everything
title: Everything from some point on
difficulty: 3
family: Combining two numbers
tags: frobenius sets number-theory
needs: division sets peano
goal_form: intro hne hadd hd
---

# Intro

`multiples_of_closed` is the result on sets of integers closed under subtraction; you may use it.
-/

/-- A nonempty set of integers closed under subtraction is the set of multiples of some $d$. -/
theorem multiples_of_closed (S : Set ℤ) (hne : S.Nonempty)
    (hsub : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) : ∃ d : ℤ, ∀ n, n ∈ S ↔ d ∣ n := by
  let H : AddSubgroup ℤ := AddSubgroup.ofSub S hne (fun {a} ha {b} hb => by
    have := hsub a ha b hb
    rw [sub_eq_add_neg] at this
    exact this)
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  refine ⟨d, fun n => ?_⟩
  have : n ∈ H ↔ d ∣ n := by rw [hd, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  exact this

/-- Let $S \subseteq \mathbb{N}$ be nonempty and closed under addition, and suppose no $d \neq 1$ divides every element of $S$. Then $S$ contains every natural number from some point on. -/
theorem gym_var2_eventually_everything (S : Set ℕ) :
    S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) → (∀ d : ℕ, (∀ s ∈ S, d ∣ s) → d = 1) → ∃ N, ∀ n ≥ N, n ∈ S := by
  hint (hidden := true) "Try `intro hne hadd hd`."
  intro hne hadd hd
  hint (hidden := true) "Suppose you knew that S contains two consecutive numbers t and t + 1. Which numbers can you then make? Try t = 4. Useful: `Int.eq_nat_or_neg a : ∃ n : ℕ, a = n ∨ a = -n`."
  hint (hidden := true) "To find consecutive numbers in S, study the set D of all differences s - t with s, t ∈ S. What is D closed under?"
  hint (hidden := true) "D is the set of multiples of some d, and d divides every s ∈ S because s = (s + s) - s. So 1 ∈ D. Then, with t, t + 1 ∈ S and n = qt + r, write n = (q - r)t + r(t + 1)."
  hint (hidden := true) "Try `obtain ⟨d, hD⟩ := multiples_of_closed {z : ℤ | ∃ s ∈ S, ∃ t ∈ S, z = s - t} ?_ ?_`."
  obtain ⟨u, hu⟩ := hne
  obtain ⟨d, hD⟩ := multiples_of_closed {z : ℤ | ∃ s ∈ S, ∃ t ∈ S, z = s - t}
    ⟨0, u, hu, u, hu, by ring⟩ (by
      rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
      exact ⟨s + t', hadd s hs t' ht', t + s', hadd t ht s' hs', by push_cast; ring⟩)
  obtain ⟨k, hk⟩ := Int.eq_nat_or_neg d
  have hkS : ∀ s ∈ S, (k : ℤ) ∣ (s : ℤ) := by
    intro s hs
    obtain ⟨c, hc⟩ := (hD s).mp ⟨s + s, hadd s hs s hs, s, hs, by push_cast; ring⟩
    rcases hk with rfl | rfl
    · exact ⟨c, hc⟩
    · exact ⟨-c, by rw [hc]; ring⟩
  have hk1 : k = 1 := hd k (fun s hs => by exact_mod_cast hkS s hs)
  have h1D : d ∣ 1 := by
    rcases hk with rfl | rfl
    · rw [hk1]
      exact ⟨1, by norm_num⟩
    · rw [hk1]
      exact ⟨-1, by norm_num⟩
  obtain ⟨s, hs, t, ht, hst⟩ := (hD 1).mpr h1D
  have hst' : s = t + 1 := by omega
  rw [hst'] at hs
  have hmul : ∀ a ∈ S, ∀ k : ℕ, (k + 1) * a ∈ S := by
    intro a ha k
    induction k with
    | zero => rw [zero_add, one_mul]; exact ha
    | succ k ih => rw [show (k + 1 + 1) * a = (k + 1) * a + a by ring]; exact hadd _ ih _ ha
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := hmul _ hs k
    rw [h0, zero_add, mul_one] at this
    exact this
  · refine ⟨t * t, fun n hn => ?_⟩
    obtain ⟨q, r, hn', hr⟩ : ∃ q r, r + t * q = n ∧ r < t :=
      ⟨n / t, n % t, by rw [add_comm]; exact Nat.div_add_mod n t, Nat.mod_lt n h0⟩
    have hq : t ≤ q := by
      by_contra hlt
      push Not at hlt
      have : t * q + t ≤ t * t := by nlinarith
      omega
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 + r := ⟨q - r - 1, by omega⟩
    have h1 := hmul t ht k
    cases r with
    | zero =>
      rw [← hn']
      rw [show 0 + t * (k + 1 + 0) = (k + 1) * t by ring]
      exact h1
    | succ r =>
      rw [← hn']
      rw [show r + 1 + t * (k + 1 + (r + 1)) = (k + 1) * t + (r + 1) * (t + 1) by ring]
      exact hadd _ h1 _ (hmul _ hs r)

/-!
# Conclusion
$S$ is only closed under addition, so it has gaps, but its set of *differences* is closed under subtraction and the earlier theorem applies there. Then one more idea, division with remainder, brings the information back to $S$.

# On paper
Let $D = \{s - t \mid s, t \in S\} \subseteq \mathbb{Z}$. It is nonempty, and closed under subtraction: $(s - t) - (s' - t') = (s + t') - (t + s')$. So $D$ is the set of multiples of some $d \in \mathbb{Z}$. Each $s \in S$ equals $(s + s) - s \in D$, so $|d|$ divides every element of $S$; hence $|d| = 1$, $d = \pm 1$ and $1 \in D$. So there is $t$ with $t, t + 1 \in S$.

By induction, $ka \in S$ for all $a \in S$ and $k \ge 1$.

If $t = 0$, then $1 \in S$, so every $n \ge 1$ is in $S$.

If $t > 0$, let $n \ge t^2$ and write $n = qt + r$ with $0 \le r < t$. Then $q \ge t > r$, and
$$n = (q - r)t + r(t + 1).$$
Here $q - r \ge 1$, so $(q - r)t \in S$. If $r = 0$ we are done; otherwise $r(t + 1) \in S$ too, and the sum $n$ is in $S$.
-/
