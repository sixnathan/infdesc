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
id: induction.hockey-stick
title: "Boss: the hockey stick"
new_theorems: Nat.choose_self zero_add
disabled_tactics: simp decide
---

# Intro

In Pascal's triangle, add the entries down a diagonal, starting at the edge. The total is the
entry just below and to the side of the last one, tracing a hockey-stick shape:

$$\sum_{i=0}^{n} \binom{i+k}{k} = \binom{n+k+1}{k+1}.$$

Two new facts: `Nat.choose_self n : n.choose n = 1` and `zero_add a : 0 + a = a`.

The step needs care: Pascal's rule must be applied to the right-hand side, and the numbers
`m + 1 + k` and `m + k + 1` must be lined up. Use `have h : m + 1 + k = m + k + 1 := by ring`
and then `rw [h]` to bring an expression into the shape you want. You can also tell a rewrite
exactly where to act by giving the lemma its arguments, as in
`rw [choose_succ_succ (m + k + 1) k]`.
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

open Nat

/-- The hockey-stick identity: $\sum_{i=0}^{n} \binom{i+k}{k} = \binom{n+k+1}{k+1}$. -/
theorem induction_hockey_stick (n k : ℕ) :
    sumBelow (fun i => (i + k).choose k) (n + 1) = (n + k + 1).choose (k + 1) := by
  hint "Induction on `n` (keep `k` fixed)."
  induction n with
  | zero =>
    hint "The sum has a single term. Unfold it with `sumBelow_succ` and `sumBelow_zero`,
      clean up with `zero_add`, and use `choose_self` on both sides."
    hint (hidden := true) "`rw [sumBelow_succ, sumBelow_zero, zero_add, zero_add, choose_self, choose_self]`"
    rw [sumBelow_succ, sumBelow_zero, zero_add, zero_add, choose_self, choose_self]
  | succ m ih =>
    hint "Peel off the last term and use `ih`."
    rw [sumBelow_succ, ih]
    hint "Goal: `(m + k + 1).choose (k + 1) + (m + 1 + k).choose k = (m + 1 + k + 1).choose (k + 1)`.
      Make the numbers match: prove `m + 1 + k = m + k + 1` with `have` and `ring`."
    have h : m + 1 + k = m + k + 1 := by ring
    hint (hidden := true) "`rw [h]`"
    rw [h]
    hint "Now apply Pascal's rule to the right-hand side only:
      `rw [choose_succ_succ (m + k + 1) k]`."
    rw [choose_succ_succ (m + k + 1) k]
    hint "The two sides are the same sum in a different order."
    hint (hidden := true) "`ring`"
    ring

/-!
# Conclusion

You have mastered weak induction. Next comes **strong induction**, where the induction
hypothesis covers *every* smaller number, not just the one before.
-/
