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
id: gym-251.generated-evens
title: Which numbers are generated?
difficulty: 3
tags: inductive-sets strong-induction
needs: inductive-sets
---
-/

/-- The smallest set containing `0` and closed under `n ↦ n + 4` and `n ↦ n + 6`. -/
inductive Gen : ℕ → Prop
  | zero : Gen 0
  | four {n : ℕ} : Gen n → Gen (n + 4)
  | six {n : ℕ} : Gen n → Gen (n + 6)

/-- Let $S$ be the smallest set of naturals with $0 \in S$ and $n + 4, n + 6 \in S$ whenever $n \in S$. Then $S$ is exactly the set of even numbers other than $2$. -/
theorem gym_251_generated_evens (n : ℕ) : Gen n ↔ n % 2 = 0 ∧ n ≠ 2 := by
  hint (hidden := true) "Forward: induction on the derivation. Backward: strong induction on `n`; $0$ and $6$ are special, and every other such $n$ is $(n - 4) + 4$ with $n - 4$ again even and not $2$."
  hint (hidden := true) "For the backward direction, `induction n using Nat.strong_induction_on with | _ n ih => …`, then `by_cases` on `n = 0` and `n = 6`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    induction h with
    | zero => omega
    | four _ ih => omega
    | six _ ih => omega
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h0 : n = 0
      · rw [h0]
        exact Gen.zero
      by_cases h6 : n = 6
      · rw [h6]
        exact Gen.six (n := 0) Gen.zero
      have h4 : Gen (n - 4) := ih (n - 4) (by omega) (by omega)
      have : n = n - 4 + 4 := by omega
      rw [this]
      exact Gen.four h4

/-!
# On paper
($\subseteq$) The set of even numbers other than $2$ contains $0$ and is closed under both rules: adding $4$ or $6$ keeps a number even, and gives at least $4$. So it contains $S$.
($\supseteq$) Strong induction on $n$, even and $n \ne 2$. If $n = 0$, $n \in S$. If $n = 6 = 0 + 6$, $n \in S$. Otherwise $n \ge 4$ and $n \ne 6$, so $n - 4$ is even, smaller than $n$, and not $2$; by the hypothesis $n - 4 \in S$, so $n = (n - 4) + 4 \in S$.
-/
