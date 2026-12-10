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

Two rewriting techniques help when an expression isn't quite in the shape you want. You can
prove the shape you want first, as in `have h : a + 1 + b = a + b + 1 := by ring`, and then
`rw [h]`. And you can tell a rewrite exactly where to act by giving the lemma its arguments,
as in `rw [mul_comm a b]`.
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
  hint "Which variable should you induct on?"
  hint (hidden := true) "Induction on `n`, keeping `k` fixed."
  hint (hidden := true) "Try `induction n with | zero => ... | succ m ih => ...`."
  induction n with
  | zero =>
    hint "The sum has a single term."
    hint (hidden := true) "Unfold it with `sumBelow_succ` and `sumBelow_zero`, clean up with
      `zero_add`, and use `choose_self` on both sides."
    hint (hidden := true) "Try `rw [sumBelow_succ, sumBelow_zero, zero_add, zero_add, choose_self, choose_self]`."
    rw [sumBelow_succ, sumBelow_zero, zero_add, zero_add, choose_self, choose_self]
  | succ m ih =>
    hint "Make `ih` usable in the goal."
    hint (hidden := true) "Peel off the last term with `sumBelow_succ`, then use `ih`."
    hint (hidden := true) "Try `rw [sumBelow_succ, ih]`."
    rw [sumBelow_succ, ih]
    hint "Goal: `(m + k + 1).choose (k + 1) + (m + 1 + k).choose k = (m + 1 + k + 1).choose (k + 1)`.
      Look closely at the numbers `m + 1 + k` and `m + k + 1`."
    hint (hidden := true) "Make the numbers match: prove `m + 1 + k = m + k + 1` with `have`
      and `ring`."
    hint (hidden := true) "Try `have h : m + 1 + k = m + k + 1 := by ring`."
    have h : m + 1 + k = m + k + 1 := by ring
    hint "Use `h`."
    hint (hidden := true) "Try `rw [h]`."
    rw [h]
    hint "Which side of the goal should Pascal's rule be applied to?"
    hint (hidden := true) "The right-hand side only. Give `choose_succ_succ` its arguments so it
      acts there."
    hint (hidden := true) "Try `rw [choose_succ_succ (m + k + 1) k]`."
    rw [choose_succ_succ (m + k + 1) k]
    hint "The two sides are the same sum in a different order."
    hint (hidden := true) "Try `ring`."
    ring

/-!
# Conclusion

You have mastered weak induction. Next comes **strong induction**, where the induction
hypothesis covers *every* smaller number, not just the one before.
-/
