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
id: strong-induction.no-descending-sequence
title: No endless staircase
blocked_theorems: WellFounded.not_rel_apply_succ
---

# Intro

There is no infinite strictly decreasing sequence of natural numbers. To feed a property to
`infinite_descent`, write it as a function:

```
fun m => m % 2 = 1
```

is the property “`m` is odd”.
-/

/-- There is no function $f : \mathbb{N} \to \mathbb{N}$ with $f(n+1) < f(n)$ for all $n$. -/
theorem strong_no_descending_sequence : ¬ ∃ f : ℕ → ℕ, ∀ n, f (n + 1) < f n := by
  hint "Take apart the assumption."
  hint (hidden := true) "Try `rintro ⟨f, hf⟩`."
  rintro ⟨f, hf⟩
  hint "Which property of numbers could you descend on?"
  hint (hidden := true) "Being a value of `f`. Prove the descent step first."
  hint (hidden := true) "Try `have step : ∀ m, (∃ n, f n = m) → ∃ k < m, (∃ n, f n = k) := by`."
  have step : ∀ m, (∃ n, f n = m) → ∃ k < m, (∃ n, f n = k) := by
    hint "Take a value `m = f n`. Which smaller value comes next?"
    hint (hidden := true) "After `rintro m ⟨n, rfl⟩`, the next value `f (n + 1)` is smaller."
    hint (hidden := true) "Try `rintro m ⟨n, rfl⟩`, then `exact ⟨f (n + 1), hf n, n + 1, rfl⟩`."
    rintro m ⟨n, rfl⟩
    exact ⟨f (n + 1), hf n, n + 1, rfl⟩
  hint "What does `infinite_descent` say, given `step`?"
  hint (hidden := true) "No number is a value of `f`. But `f 0` is."
  hint (hidden := true) "Try `exact infinite_descent _ step (f 0) ⟨0, rfl⟩`."
  exact infinite_descent _ step (f 0) ⟨0, rfl⟩

/-!
# Conclusion

The same fact holds for any *well-founded* order. It is how you prove an algorithm terminates: find a natural number that drops at every step.

# On paper
Suppose for contradiction that $f : \mathbb{N} \to \mathbb{N}$ satisfies $f(n+1) < f(n)$ for all $n$. Let $P(m)$ say that $m$ is a value of $f$, that is, $m = f(n)$ for some $n$. If $m = f(n)$, then $f(n+1)$ is a value of $f$ smaller than $m$. By infinite descent, no natural number is a value of $f$. But $f(0)$ is one, a contradiction.
-/
