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
id: probability.nonneg
title: Probabilities are not negative
new_theorems: prob_empty
disabled_tactics: simp norm_num field_simp
---

# Intro

A probability is a count divided by a count, so it is never negative.

```
positivity
```

proves `0 ≤ e` and `0 < e` from the way `e` is built: casts of natural numbers and quotients of
nonnegative numbers are nonnegative.
-/

/-- The uniform probability of an event `A` in a finite sample space `Ω`: the fraction of
outcomes that lie in `A`. -/
def prob {Ω : Type} [Fintype Ω] (A : Finset Ω) : ℚ := A.card / Fintype.card Ω

/-- Proved in an earlier level. -/
lemma prob_univ {Ω : Type} [Fintype Ω] [Nonempty Ω] : prob (Finset.univ : Finset Ω) = 1 := by
  unfold prob
  rw [Finset.card_univ]
  apply div_self
  exact_mod_cast Fintype.card_ne_zero

/-- Proved in an earlier level. -/
lemma prob_empty {Ω : Type} [Fintype Ω] : prob (∅ : Finset Ω) = 0 := by
  unfold prob
  rw [Finset.card_empty]
  push_cast
  rw [zero_div]

/-- For every event $A$, $0 \le \mathbb{P}[A]$. -/
theorem probability_nonneg {Ω : Type} [Fintype Ω] (A : Finset Ω) : 0 ≤ prob A := by
  hint "Unfold `prob`. How is the fraction built?"
  hint (hidden := true) "Try `unfold prob`, then `positivity`."
  unfold prob
  positivity

/-!
# Conclusion

This is the first of the book's probability axioms. The second, $\mathbb{P}[\Omega] = 1$, you
proved two levels ago.

# On paper
Let $A$ be an event. Then $\mathbb{P}[A] = |A| / |\Omega|$ is a quotient of two natural numbers, each of which is nonnegative, so $\mathbb{P}[A] \ge 0$.
-/
