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
id: gym-book-3.common-divisors
title: "Common divisors are the divisors of the gcd"
difficulty: 2
tags: gcd sets number-theory
needs: division set-operations
---
-/

/-- For $n \in \mathbb{N}$ let $D_n$ be the set of divisors of $n$. Then $D_a \cap D_b = D_{\gcd(a,b)}$ for all $a, b \in \mathbb{N}$. (Book, Exercise 7.1.18, for natural numbers) -/
theorem book3_common_divisors (a b : ℕ) :
    {d : ℕ | d ∣ a} ∩ {d | d ∣ b} = {d | d ∣ Nat.gcd a b} := by
  hint (hidden := true) "Show both inclusions. A common divisor divides the gcd; a divisor of the gcd divides $a$ and $b$ by transitivity."
  hint (hidden := true) "`Nat.dvd_gcd`, `Nat.gcd_dvd_left a b` and `Nat.gcd_dvd_right a b` are the facts you need, with `dvd_trans : a ∣ b → b ∣ c → a ∣ c`."
  hint (hidden := true) "Try `ext d`, then `simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]`."
  ext d
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · hint (hidden := true) "Try `rintro ⟨ha, hb⟩`, then `exact Nat.dvd_gcd ha hb`."
    rintro ⟨ha, hb⟩
    exact Nat.dvd_gcd ha hb
  · hint (hidden := true) "Try `intro h`, then `exact ⟨dvd_trans h (Nat.gcd_dvd_left a b), dvd_trans h (Nat.gcd_dvd_right a b)⟩`."
    intro h
    exact ⟨dvd_trans h (Nat.gcd_dvd_left a b), dvd_trans h (Nat.gcd_dvd_right a b)⟩

/-!
# On paper
Let $g = \gcd(a, b)$. If $d \in D_a \cap D_b$ then $d$ is a common divisor of $a$ and $b$, so $d \mid g$ by the
defining property of greatest common divisors; thus $d \in D_g$. Conversely if $d \mid g$, then since $g \mid a$
and $g \mid b$, transitivity of divisibility gives $d \mid a$ and $d \mid b$, so $d \in D_a \cap D_b$.
-/
