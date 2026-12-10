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
id: induction.sum-first-n
title: Adding up 0 to n
new_theorems: sumBelow_succ mul_add
new_definitions: sumBelow
---

# Intro

The classic first induction proof: $0 + 1 + 2 + \dots + n = \frac{n(n+1)}{2}$. Division is
awkward in `ℕ`, so we prove it doubled:

$$2 \sum_{i=0}^{n} i = n(n+1).$$

A sum like $f(0) + f(1) + \dots + f(n-1)$ is defined by recursion, just like `plus`
in the Peano world. Here it is `sumBelow f n`:

    sumBelow f 0       = 0
    sumBelow f (n + 1) = sumBelow f n + f n

So $\sum_{i=0}^{n} i$ is `sumBelow (fun i => i) (n + 1)`, where `fun i => i` is the function
$i \mapsto i$. The second equation is `sumBelow_succ`: a sum with one more term is the old
sum plus the last term.

Also new: the distributive law `mul_add a b c : a * (b + c) = a * b + a * c`.
-/

/-- `sumBelow f n` is `f 0 + f 1 + ⋯ + f (n - 1)`, defined by recursion on `n`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

lemma sumBelow_zero (f : ℕ → ℕ) : sumBelow f 0 = 0 := rfl

lemma sumBelow_succ (f : ℕ → ℕ) (n : ℕ) : sumBelow f (n + 1) = sumBelow f n + f n := rfl

open Nat

/-- For every $n$: $2\sum_{i=0}^{n} i = n(n+1)$. -/
theorem induction_sum_first_n (n : ℕ) : 2 * sumBelow (fun i => i) (n + 1) = n * (n + 1) := by
  hint "The statement is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Both sides are small numbers."
    hint (hidden := true) "Lean can evaluate this small sum. Try `rfl`."
    rfl
  | succ k ih =>
    hint "How does the sum in the goal relate to the sum in `ih`?"
    hint (hidden := true) "It has one more term. Peel the last term off with `sumBelow_succ`."
    hint (hidden := true) "Try `rw [sumBelow_succ]`."
    rw [sumBelow_succ]
    hint "Can you make the left side of `ih` appear in the goal?"
    hint (hidden := true) "The goal is `2 * (sumBelow (fun i => i) (k + 1) + (k + 1)) = …`.
      Distribute with `mul_add`, and then the left part is exactly the left side of `ih`."
    hint (hidden := true) "Try `rw [mul_add, ih]`."
    rw [mul_add, ih]
    hint "Only algebra is left."
    hint (hidden := true) "Try `ring`."
    ring

/-!
# Conclusion

Informally: "Suppose $2\sum_{i=0}^{k} i = k(k+1)$. Then
$2\sum_{i=0}^{k+1} i = k(k+1) + 2(k+1) = (k+1)(k+2)$." The Lean proof follows the same
steps: peel off the last term, use the hypothesis, simplify.
-/
