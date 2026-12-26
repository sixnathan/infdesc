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
id: convergence.eventually-constant
title: Eventually constant
goal_form: intro h
---

# Intro

Convergence only cares what happens *eventually*: changing finitely many terms does not change the
limit.

> `intro` sees through `ConvergesTo` by itself, so `unfold` is optional.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A sequence that equals $5$ from the tenth term on converges to $5$. -/
theorem convergence_eventually_constant (a : ℕ → ℝ) :
    (∀ n ≥ 10, a n = 5) → ConvergesTo a 5 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Same skeleton: let `ε > 0` be given."
  hint (hidden := true) "Try `intro ε hε`."
  intro ε hε
  hint "Choose `N`. From which index on do you know `a n`?"
  hint (hidden := true) "`N = 0` says nothing about `a 0`. Look at `{h}`."
  hint (hidden := true) "Try `use 10`."
  use 10
  hint (hidden := true) "Try `intro n hn`."
  intro n hn
  hint "What does `{h}` tell you about `a n`?"
  hint (hidden := true) "Try `rw [{h} n {hn}]`."
  rw [h n hn]
  hint "The rest is a computation, as before."
  hint (hidden := true) "Try `norm_num`, then `exact {hε}`."
  norm_num
  exact hε

/-!
# Conclusion

In the book's words: an *eventually constant* sequence converges to that constant.

# On paper
Let $\varepsilon > 0$ and take $N = 10$. For every $n \ge 10$ we have $a_n = 5$ by hypothesis, so $|a_n - 5| = 0 < \varepsilon$. Hence $a_n \to 5$.
-/
