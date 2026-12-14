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

In Pascal's triangle, the entries down a diagonal from the edge add up to the entry just below
the last one, on the other side: a hockey stick.

New: `choose_self n : n.choose n = 1` and `zero_add a : 0 + a = a`. To steer a rewrite, prove
the shape you need first, or give the lemma its arguments:

```
have h : a + 1 + b = a + b + 1 := by ring
rw [mul_comm a b]
```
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
    hint (hidden := true) "Unfold the sum, then `zero_add` and `choose_self`, twice each."
    hint (hidden := true) "Try `rw [sumBelow_succ, sumBelow_zero, zero_add, zero_add, choose_self, choose_self]`."
    rw [sumBelow_succ, sumBelow_zero, zero_add, zero_add, choose_self, choose_self]
  | succ m ih =>
    hint "Make `ih` usable in the goal."
    hint (hidden := true) "Peel off the last term with `sumBelow_succ`, then use `ih`."
    hint (hidden := true) "Try `rw [sumBelow_succ, ih]`."
    rw [sumBelow_succ, ih]
    hint "Look closely at `m + 1 + k` and `m + k + 1`."
    hint (hidden := true) "Make them match: `have`, proved by `ring`."
    hint (hidden := true) "Try `have h : m + 1 + k = m + k + 1 := by ring`."
    have h : m + 1 + k = m + k + 1 := by ring
    hint "Use `h`."
    hint (hidden := true) "Try `rw [h]`."
    rw [h]
    hint "Which side of the goal needs Pascal's rule?"
    hint (hidden := true) "Only the right. Give `choose_succ_succ` its arguments."
    hint (hidden := true) "Try `rw [choose_succ_succ (m + k + 1) k]`."
    rw [choose_succ_succ (m + k + 1) k]
    hint "The two sides are the same sum in a different order."
    hint (hidden := true) "Try `ring`."
    ring

/-!
# On paper
Fix $k$; we use induction on $n$. For $n = 0$ the sum has the single term $\binom{k}{k} = 1$, and $\binom{k+1}{k+1} = 1$. Suppose $\sum_{i=0}^{m} \binom{i+k}{k} = \binom{m+k+1}{k+1}$. Then, by Pascal's rule,
$$\sum_{i=0}^{m+1} \binom{i+k}{k} = \binom{m+k+1}{k+1} + \binom{m+k+1}{k} = \binom{m+k+2}{k+1},$$
which is the statement for $m+1$. By induction, the identity holds for every $n$.
-/
