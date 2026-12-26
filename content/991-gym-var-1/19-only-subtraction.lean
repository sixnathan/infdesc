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
id: gym-var-1.only-subtraction
title: "Starting from six and ten"
difficulty: 2
tags: sets divisibility integers
family: The smallest closed set
needs: sets strong-induction
---
-/

/-- Call a set $S \subseteq \mathbb{Z}$ *good* if $6 \in S$, $10 \in S$, and $a - b \in S$ for all $a, b \in S$. An integer $n$ belongs to every good set if and only if $n$ is even. -/
theorem gym_var1_only_subtraction (n : ℤ) :
    (∀ S : Set ℤ, 6 ∈ S → 10 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) → n ∈ S) ↔ 2 ∣ n := by
  hint (hidden := true) "In one direction you may choose the set $S$. In the other $S$ is given, and you must find out what it contains. Useful: `induction k using Int.induction_on` proves a statement for every integer `k`, with cases for $0$, $i \\to i + 1$ and $-i \\to -i - 1$."
  hint (hidden := true) "($\\Rightarrow$) Choose the set of even numbers. ($\\Leftarrow$) Get $4$, then $2$, $0$ and $-2$. Can you add, if you can only subtract?"
  hint (hidden := true) "($\\Leftarrow$) Show $2k \\in S$ for all integers $k$ by induction up and down: $2k + 2 = 2k - (-2)$."
  hint (hidden := true) "Try `constructor`, then `intro h` and `have h2 := h {m | 2 ∣ m}`."
  constructor
  · intro h
    apply h {m | 2 ∣ m}
    · use 3
      norm_num
    · use 5
      norm_num
    · rintro a ⟨x, hx⟩ b ⟨y, hy⟩
      use x - y
      rw [hx, hy]
      ring
  · rintro ⟨k, rfl⟩ S h6 h10 hsub
    have h4 : (4 : ℤ) ∈ S := hsub 10 h10 6 h6
    have h2 : (2 : ℤ) ∈ S := hsub 6 h6 4 h4
    have h0 : (0 : ℤ) ∈ S := hsub 2 h2 2 h2
    have hm2 : (-2 : ℤ) ∈ S := hsub 0 h0 2 h2
    induction k using Int.induction_on with
    | zero => exact h0
    | succ i ih =>
      have h := hsub _ ih _ hm2
      rw [show (2 : ℤ) * (i + 1) = 2 * i - -2 by ring]
      exact h
    | pred i ih =>
      have h := hsub _ ih _ h2
      rw [show (2 : ℤ) * (-i - 1) = 2 * -i - 2 by ring]
      exact h

/-!
# Conclusion
"In every good set" describes the *smallest* good set. There are two separate jobs: to bound it from above, exhibit one good set; to bound it from below, build elements using the rules.

# On paper
($\Rightarrow$) The set $E$ of even integers is good: $6$ and $10$ are even, and the difference of two even numbers is even. If $n$ belongs to every good set, then $n \in E$.

($\Leftarrow$) Let $S$ be a good set. Then $4 = 10 - 6$, $2 = 6 - 4$, $0 = 2 - 2$ and $-2 = 0 - 2$ are in $S$. We show $2k \in S$ for all $k \in \mathbb{Z}$. It holds for $k = 0$. If $2k \in S$, then $2(k+1) = 2k - (-2) \in S$ and $2(k-1) = 2k - 2 \in S$. By induction upwards and downwards from $0$, every even number is in $S$. As $S$ was any good set, every even number is in every good set.
-/
