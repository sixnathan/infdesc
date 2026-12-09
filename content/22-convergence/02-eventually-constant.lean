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
---

# Intro

Convergence only cares about what happens *eventually*: changing finitely many terms does not
affect the limit. For instance, if `a n = 5` for all `n ≥ 10`, whatever the first ten terms are,
`a` converges to `5`.

**Informal proof.** Let `ε > 0` and take `N = 10`. For `n ≥ 10` we have $a_n = 5$, so
$|a_n - 5| = 0 < ε$.

Here the choice of `N` matters: with `N = 0`, you would know nothing about `a 0`.

(`intro` can see through the definition `ConvergesTo` by itself, so `unfold` is optional.)
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A sequence that equals $5$ from the tenth term on converges to $5$. -/
theorem convergence_eventually_constant (a : ℕ → ℝ) (h : ∀ n ≥ 10, a n = 5) :
    ConvergesTo a 5 := by
  hint "Same skeleton: `intro ε hε`, then pick the right `N`."
  intro ε hε
  hint (hidden := true) "`use 10`"
  use 10
  intro n hn
  hint "Now `{h} n {hn} : a n = 5`. Rewrite with it: `rw [{h} n {hn}]`."
  rw [h n hn]
  hint (hidden := true) "`norm_num` reduces the goal to `0 < ε`; then `exact {hε}`."
  norm_num
  exact hε

/-!
# Conclusion

In the book's language: a sequence that is *eventually* constant converges to that constant.
-/
