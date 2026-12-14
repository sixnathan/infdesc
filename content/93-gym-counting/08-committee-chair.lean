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
id: gym-counting.committee-chair
title: A committee and its chair
difficulty: 2
tags: binomial
---
-/

/-- For all $n, k$: $(k+1)\binom{n+1}{k+1} = (n+1)\binom{n}{k}$. -/
theorem gym_committee_chair (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  hint (hidden := true) "Count committees of $k+1$ people from $n+1$ with a chosen chair, in two ways. In Lean, Mathlib has the identity as `Nat.add_one_mul_choose_eq`, sides swapped."
  hint (hidden := true) "Record `Nat.add_one_mul_choose_eq n k` and rearrange with `linarith`."
  hint (hidden := true) "Try `have h := Nat.add_one_mul_choose_eq n k`."
  have h := Nat.add_one_mul_choose_eq n k
  linarith

/-!
# On paper
Count pairs (committee $C$, chair $c \in C$) where $C$ is a $(k+1)$-subset of a set of $n+1$
people. Choosing $C$ first and then $c$ gives $\binom{n+1}{k+1}(k+1)$. Choosing the chair first
($n+1$ ways) and then the other $k$ members from the remaining $n$ people gives
$(n+1)\binom{n}{k}$. Both count the same set, so they are equal.
-/
