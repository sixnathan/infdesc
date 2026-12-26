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
id: gym-number-theory.square-mod-four
title: "Squares modulo four"
difficulty: 1
tags: modular parity
needs: numbers
---
-/

/-- For every integer $n$, $n^2$ leaves remainder $0$ or $1$ on division by $4$. -/
theorem gym_nt_square_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  hint (hidden := true) "$n$ is $2k$ or $2k + 1$; expand the square and read off the remainder."
  hint (hidden := true) "$(2k+1)^2 = 4(k^2 + k) + 1$; `omega` treats `k ^ 2` as an unknown."
  hint (hidden := true) "Try `obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n`."
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [e]
    omega
  · have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [e]
    omega

/-!
# On paper
Every integer is $2k$ or $2k + 1$ for some $k \in \mathbb{Z}$. In the first case $n^2 = 4k^2$ has
remainder $0$. In the second $n^2 = 4k^2 + 4k + 1 = 4(k^2 + k) + 1$ has remainder $1$.
-/
