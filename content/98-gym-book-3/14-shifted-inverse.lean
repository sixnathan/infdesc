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
id: gym-book-3.shifted-inverse
title: "Inverses modulo n are not unique"
difficulty: 1
tags: modular number-theory
needs: modular
goal_form: intro h k
---
-/

/-- Let $n$ be a modulus, $a \in \mathbb{Z}$, and $u$ a multiplicative inverse of $a$ modulo $n$. Then $u + kn$ is a multiplicative inverse of $a$ modulo $n$ for every $k \in \mathbb{Z}$. (Book, Exercise 7.3.13) -/
theorem book3_shifted_inverse (n a u : ℤ) :
    a * u ≡ 1 [ZMOD n] → ∀ k : ℤ, a * (u + k * n) ≡ 1 [ZMOD n] := by
  hint (hidden := true) "Try `intro h k`."
  intro h k
  hint (hidden := true) "$a(u + kn) = au + (ak)n$, and $(ak)n \\equiv 0$."
  hint (hidden := true) "In divisibility form: from `n ∣ 1 - a * u`, show `n ∣ 1 - a * (u + k * n)`. Take the witness `c - a * k`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd] at *`."
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨c, hc⟩ := h
  exact ⟨c - a * k, by rw [mul_sub, ← hc]; ring⟩

/-!
# On paper
We have $a(u + kn) = au + (ak)n$. Since $n \mid (ak)n$, $a(u + kn) \equiv au \pmod n$, and $au \equiv 1 \pmod n$ by
assumption. By transitivity $a(u + kn) \equiv 1 \pmod n$, so $u + kn$ is also a multiplicative inverse of $a$.
-/
