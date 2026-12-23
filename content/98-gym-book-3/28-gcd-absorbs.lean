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
tags: number-theory gcd
disabled_tactics: simp norm_num
---
-/

/-- Always, sometimes or never: for $a, b \in \mathbb{Z}$, $\gcd(a, b) = \gcd(a, \gcd(a, b))$. Always. (Book, Exercise 7.E.24) -/
theorem book3_gcd_absorbs (a b : ℤ) : Int.gcd a (Int.gcd a b) = Int.gcd a b := by
  hint (hidden := true) "If $g \\mid a$, then $\\gcd(a, g) = |g|$. Here $g = \\gcd(a, b) \\geq 0$ divides $a$."
  hint (hidden := true) "Unfold `Int.gcd` to `Nat.gcd` of absolute values; then `Int.natAbs_natCast` and `Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)`."
  hint (hidden := true) "Try `unfold Int.gcd`."
  unfold Int.gcd
  rw [Int.natAbs_natCast]
  exact Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)

/-!
# On paper
Let $g = \gcd(a, b) \geq 0$. Then $g \mid a$ and $g \mid g$, so $g$ is a common divisor of $a$ and $g$; and every common divisor
of $a$ and $g$ divides $g$. So $g$ is a non-negative greatest common divisor of $a$ and $g$, i.e. $\gcd(a, g) = g$.
-/
