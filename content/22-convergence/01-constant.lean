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

The simplest sequence is a constant one: `a n = c` for every `n`. It certainly converges to `c`.

In Lean, the sequence is written `fun _ => c` ("the function sending anything to `c`").
`ConvergesTo a L` is a definition: it says that for every `ε > 0` there is `N` such that
$|a_n - L| < ε$ for all `n ≥ N`. The tactic `unfold ConvergesTo` replaces the name in the goal by
this definition, so that you can see its quantifiers. Each quantifier is then handled with the
tactics from the Quantifiers world.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A constant sequence converges to its value. -/
theorem convergence_constant (c : ℝ) : ConvergesTo (fun _ => c) c := by
  hint "`ConvergesTo` is a definition. Make its quantifiers visible first."
  hint (hidden := true) "Try `unfold ConvergesTo`."
  unfold ConvergesTo
  hint "The goal begins *for all ε > 0*."
  hint (hidden := true) "Introduce `ε` and the hypothesis `0 < ε`: `intro ε hε`."
  intro ε hε
  hint "Now you must choose `N`. For a constant sequence, does the choice matter?"
  hint (hidden := true) "Any `N` works here. Try `use 0`."
  use 0
  hint "The goal is a *for all n ≥ 0* statement."
  hint (hidden := true) "`intro n hn`"
  intro n hn
  hint "The left-hand side is `|c - c|`, which is just a computation."
  hint (hidden := true) "Try `norm_num`; it reduces the goal to `0 < ε`."
  norm_num
  hint "What is left is one of your hypotheses."
  hint (hidden := true) "`exact {hε}`"
  exact hε

/-!
# Conclusion

That is the skeleton of every convergence proof: `intro ε hε`, `use N`, `intro n hn`, estimate.
Here the choice of `N` did not matter. Usually it does.
-/
