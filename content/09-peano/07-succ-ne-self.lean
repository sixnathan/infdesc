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

Your first real proof by induction.
-/

/-- For every natural number $n$, $n + 1 \neq n$. -/
theorem peano_succ_ne_self (n : ℕ) : n + 1 ≠ n := by
  hint "The claim is about every natural number `n`."
  hint (hidden := true) "Use induction on `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "Which Peano axiom is about `0`?"
    hint (hidden := true) "`Nat.succ_ne_zero 0 : 0 + 1 ≠ 0`."
    hint (hidden := true) "Try `exact Nat.succ_ne_zero 0`."
    exact Nat.succ_ne_zero 0
  | succ k ih =>
    hint "The goal is a `≠`, an implication in disguise."
    hint (hidden := true) "Assume the equation you want to refute."
    hint (hidden := true) "Try `intro h`."
    intro h
    hint "Which axiom simplifies an equation between successors?"
    hint (hidden := true) "`Nat.succ.inj h : k + 1 = k`. What does `ih` say?"
    hint (hidden := true) "Try `exact ih (Nat.succ.inj h)`."
    exact ih (Nat.succ.inj h)

/-!
# Conclusion

The base case used "zero is not a successor", the step "successor is injective", and induction glued them: all three axioms in one proof.

# On paper

We use induction on $n$.

Base case: $0 + 1 \ne 0$, because $0$ is not a successor.

Induction step: suppose $k + 1 \ne k$, and suppose for contradiction that $(k + 1) + 1 = k + 1$. These are the successors of $k + 1$ and of $k$, so by injectivity of the successor function, $k + 1 = k$, contradicting the induction hypothesis. Hence $(k + 1) + 1 \ne k + 1$.
-/
