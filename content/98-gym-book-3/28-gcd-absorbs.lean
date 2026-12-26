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
id: gym-book-3.gcd-absorbs
title: "gcd(a, gcd(a, b)) = gcd(a, b)"
difficulty: 1
tags: gcd number-theory
disabled_tactics: simp norm_num
needs: division
---
-/

/-- For $a, b \in \mathbb{N}$, $\gcd(a, b) = \gcd(a, \gcd(a, b))$. (Book, Exercise 7.E.24, for natural numbers) -/
theorem book3_gcd_absorbs (a b : ℕ) : Nat.gcd a (Nat.gcd a b) = Nat.gcd a b := by
  hint (hidden := true) "Show that each side divides the other."
  hint (hidden := true) "`dvd_antisymm`; for one direction `Nat.gcd_dvd_right`, for the other `Nat.dvd_gcd`."
  hint (hidden := true) "Try `apply dvd_antisymm`."
  apply dvd_antisymm
  · hint (hidden := true) "Try `exact Nat.gcd_dvd_right a (Nat.gcd a b)`."
    exact Nat.gcd_dvd_right a (Nat.gcd a b)
  · hint (hidden := true) "Try `exact Nat.dvd_gcd (Nat.gcd_dvd_left a b) (dvd_refl _)`."
    exact Nat.dvd_gcd (Nat.gcd_dvd_left a b) (dvd_refl _)

/-!
# On paper
Let $g = \gcd(a, b)$. Then $\gcd(a, g)$ divides $g$. Conversely $g \mid a$ and $g \mid g$, so $g$ is a common divisor
of $a$ and $g$ and divides $\gcd(a, g)$. Two natural numbers that divide each other are equal.
-/
