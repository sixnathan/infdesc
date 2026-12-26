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
id: gym-number-theory.consecutive-even
title: "Consecutive numbers"
difficulty: 1
tags: divisibility parity
needs: numbers
---
-/

/-- For every $n \in \mathbb{N}$, $2 \mid n(n+1)$. -/
theorem gym_nt_consecutive_even (n : ℕ) : 2 ∣ n * (n + 1) := by
  hint (hidden := true) "Split on whether $n$ is even or odd; one of the two factors is even."
  hint (hidden := true) "Write $n = k + k$ or $n = 2k + 1$ and give the quotient explicitly."
  hint (hidden := true) "Try `rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩`."
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · use k * (k + k + 1)
    ring
  · use (2 * k + 1) * (k + 1)
    ring

/-!
# On paper
If $n = 2k$ is even then $n(n+1) = 2 \cdot k(2k+1)$. If $n = 2k + 1$ is odd then $n + 1 = 2(k+1)$, so
$n(n+1) = 2 \cdot (2k+1)(k+1)$. Either way $n(n+1)$ is even.
-/
