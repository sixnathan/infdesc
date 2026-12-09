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

**Informal proof.** Let `ε > 0`. Take `N = 0`. For any `n ≥ 0`, $|a_n - c| = |c - c| = 0 < ε$.

In Lean, the sequence is written `fun _ => c` ("the function sending anything to `c`").
`ConvergesTo` is a definition, so first `unfold ConvergesTo` to see the quantifiers. Then the
informal proof translates line by line:

* *let ε > 0* is `intro ε hε`,
* *take N = 0* is `use 0`,
* *for any n ≥ N* is `intro n hn`,
* the estimate is `norm_num`, which computes $|c - c| = 0$.
-/

def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

/-- A constant sequence converges to its value. -/
theorem convergence_constant (c : ℝ) : ConvergesTo (fun _ => c) c := by
  hint "Start by unfolding the definition: `unfold ConvergesTo`."
  unfold ConvergesTo
  hint "The goal begins *for all ε > 0*. Introduce `ε` and the hypothesis `0 < ε`: `intro ε hε`."
  intro ε hε
  hint "Now choose `N`. Any `N` works here; take `use 0`."
  use 0
  hint "Let `n ≥ 0` be given: `intro n hn`."
  intro n hn
  hint "The goal is `|(fun _ => c) n - c| < ε`, which simplifies to `0 < ε`. Try `norm_num`."
  norm_num
  hint (hidden := true) "What is left is exactly `{hε}`."
  exact hε

/-!
# Conclusion

That is the skeleton of every convergence proof: `intro ε hε`, `use N`, `intro n hn`, estimate.
Here the choice of `N` did not matter. Usually it does.
-/
