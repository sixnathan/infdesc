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
id: gym-induction.doubling-sequence
title: Double and add one
difficulty: 1
tags: recurrences induction
needs: induction
---

# Intro

The sequence $a_0 = 1$, $a_{n+1} = 2a_n + 1$ is `seqA` in Lean.
-/

/-- `seqA 0 = 1` and `seqA (n + 1) = 2 * seqA n + 1`. -/
def seqA : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * seqA n + 1

/-- For every $n$, $a_n + 1 = 2^{n+1}$, where $a_0 = 1$ and $a_{n+1} = 2a_n + 1$. -/
theorem gym_induction_doubling_sequence (n : ℕ) : seqA n + 1 = 2 ^ (n + 1) := by
  hint (hidden := true) "Induct on $n$. In the step, unfold $a_{k+1}$ to $2a_k + 1$ (it holds by definition, so `show` can do it)."
  hint (hidden := true) "Try `induction n with | zero => rfl | succ k ih => ...`."
  induction n with
  | zero => rfl
  | succ k ih =>
    show 2 * seqA k + 1 + 1 = 2 ^ (k + 1 + 1)
    rw [pow_succ]
    omega

/-!
# On paper
By induction on $n$. For $n = 0$, $a_0 + 1 = 2 = 2^1$. Suppose $a_k + 1 = 2^{k+1}$. Then
$$a_{k+1} + 1 = 2a_k + 2 = 2(a_k + 1) = 2 \cdot 2^{k+1} = 2^{k+2}.$$
So $a_n = 2^{n+1} - 1$: the closed form was found by computing $1, 3, 7, 15$ and guessing, and induction confirms it.
-/
