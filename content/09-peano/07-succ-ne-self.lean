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
id: peano.succ-ne-self
title: No number is its own successor
disabled_tactics: omega decide norm_num linarith nlinarith positivity contradiction simp
blocked_theorems: Nat.succ_ne_self Nat.add_one_ne_self Nat.ne_add_one
---

# Intro

Time for a first real proof by induction, using the two axioms from earlier levels along the
way.

**Claim.** For every `n`, we have `n + 1 ≠ n`.

* Base case: `0 + 1 ≠ 0`, because `0` is not a successor.
* Induction step: assume `k + 1 ≠ k`. If `(k + 1) + 1 = k + 1`, then injectivity strips a
  successor from both sides and gives `k + 1 = k`, contradicting the induction hypothesis.
-/

/-- For every natural number $n$, $n + 1 \neq n$. -/
theorem peano_succ_ne_self (n : ℕ) : n + 1 ≠ n := by
  hint "Start the induction: `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "The goal `0 + 1 ≠ 0` is an instance of one of the Peano axioms."
    hint (hidden := true) "`exact Nat.succ_ne_zero 0`"
    exact Nat.succ_ne_zero 0
  | succ k ih =>
    hint "Now `ih : k + 1 ≠ k`. Assume the equation you want to refute with `intro h`."
    intro h
    hint "`Nat.succ.inj h` gives `k + 1 = k`. What does `ih` say about that?"
    hint (hidden := true) "`exact ih (Nat.succ.inj h)`"
    exact ih (Nat.succ.inj h)

/-!
# Conclusion

Notice the shape: the base case used "zero is not a successor", the step used "successor is
injective", and induction glued them together. All three axioms in one proof.
-/
