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
id: convergence.constant
title: Constant sequences
new_definitions: ConvergesTo
---

# Intro

**Definition.** `ConvergesTo a L` says: for every `ε > 0` there is `N` with $|a_n - L| < ε$ for
all `n ≥ N`. Unfolding the name shows these quantifiers. The constant sequence is written
`fun _ => c`.

Type `\e` for ε.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A constant sequence converges to its value. -/
theorem convergence_constant (c : ℝ) : ConvergesTo (fun _ => c) c := by
  hint "`ConvergesTo` is a definition. Make its quantifiers visible."
  hint (hidden := true) "Try `unfold ConvergesTo`."
  unfold ConvergesTo
  hint "The goal begins *for all ε > 0*."
  hint (hidden := true) "Try `intro ε hε`."
  intro ε hε
  hint "Choose `N`. Does the choice matter for a constant sequence?"
  hint (hidden := true) "Any `N` works. Try `use 0`."
  use 0
  hint "The goal is a *for all n ≥ 0* statement."
  hint (hidden := true) "Try `intro n hn`."
  intro n hn
  hint "`|c - c|` is a computation."
  hint (hidden := true) "Try `norm_num`."
  norm_num
  hint "What is left is one of your hypotheses."
  hint (hidden := true) "Try `exact {hε}`."
  exact hε

/-!
# Conclusion

That is the skeleton of every convergence proof: `intro ε hε`, `use N`, `intro n hn`, estimate.
Usually the choice of `N` is the real work.

# On paper
Let $\varepsilon > 0$ and take $N = 0$. For every $n \ge 0$ the $n$-th term is $c$, so $|a_n - c| = |c - c| = 0 < \varepsilon$. Hence the constant sequence converges to $c$.
-/
