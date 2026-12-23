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
id: induction.choose-one
title: Binomial coefficients
new_theorems: Nat.choose_succ_succ Nat.choose_zero_right
new_definitions: Nat.choose
disabled_tactics: simp norm_num
---

# Intro

**Definition.** The *binomial coefficient* $\binom{n}{k}$, `n.choose k`, counts the ways to
choose $k$ things out of $n$. It follows Pascal's triangle:

$$\binom{n}{0} = 1, \qquad \binom{0}{k+1} = 0, \qquad
\binom{n+1}{k+1} = \binom{n}{k} + \binom{n}{k+1}.$$

The first and last are `choose_zero_right` and `choose_succ_succ`.
-/

open Nat

/-- For every $n$: $\binom{n}{1} = n$. -/
theorem induction_choose_one (n : ℕ) : n.choose 1 = n := by
  hint "The statement is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "`choose 0 1` is one of the defining equations."
    hint (hidden := true) "It holds by definition. Try `rfl`."
    rfl
  | succ k ih =>
    hint "Which rule applies to `(k + 1).choose 1`?"
    hint (hidden := true) "`1` is `0 + 1`, so Pascal's rule applies."
    hint (hidden := true) "Try `rw [choose_succ_succ]`."
    rw [choose_succ_succ]
    hint "Now you see `k.choose 0` and `k.choose 1`."
    hint (hidden := true) "`ih` handles one, `choose_zero_right` the other."
    hint (hidden := true) "Try `rw [ih, choose_zero_right]` and then `ring`."
    rw [ih, choose_zero_right]
    ring

/-!
# Conclusion

Lean read `1` as `0 + 1` so that Pascal's rule applied, just as it read numerals as successors in the Peano world.

# On paper
By induction on $n$. For $n = 0$, $\binom{0}{1} = 0$ by definition. Suppose $\binom{k}{1} = k$. By Pascal's rule,
$$\binom{k+1}{1} = \binom{k}{0} + \binom{k}{1} = 1 + k.$$
By induction, $\binom{n}{1} = n$ for every $n$.
-/
