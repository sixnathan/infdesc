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
id: gym-number-theory.gcd-add-multiple
title: "The Euclidean step"
difficulty: 2
tags: gcd divisibility
disabled_tactics: simp norm_num
needs: division
---
-/

/-- For all $a, b, k \in \mathbb{N}$, $\gcd(a + kb, b) = \gcd(a, b)$. -/
theorem gym_nt_gcd_add_multiple (a b k : ℕ) : Nat.gcd (a + k * b) b = Nat.gcd a b := by
  hint (hidden := true) "Show each gcd divides the other: the pairs $(a + kb, b)$ and $(a, b)$ have the same common divisors."
  hint (hidden := true) "Use `Nat.dvd_antisymm`, then `Nat.dvd_gcd` on each side."
  hint (hidden := true) "Try `apply Nat.dvd_antisymm`."
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (a + k * b) b ∣ a + k * b := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (a + k * b) b ∣ k * b := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) k
      exact (Nat.dvd_add_left h2).mp h1
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · exact dvd_add (Nat.gcd_dvd_left a b) (Dvd.dvd.mul_left (Nat.gcd_dvd_right a b) k)
    · exact Nat.gcd_dvd_right _ _

/-!
# On paper
Let $g = \gcd(a + kb, b)$. Then $g \mid b$, so $g \mid kb$, and $g \mid (a + kb) - kb = a$. Thus $g$ is a
common divisor of $a$ and $b$, so $g \mid \gcd(a, b)$. Conversely $h = \gcd(a, b)$ divides $a$ and $kb$,
hence $a + kb$, and $b$; so $h \mid g$. Two natural numbers dividing each other are equal.
-/
