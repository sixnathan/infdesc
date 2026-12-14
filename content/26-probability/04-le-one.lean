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
id: probability.le-one
title: Probabilities are at most one
new_theorems: prob_nonneg div_le_one_of_le₀ Finset.card_le_univ
disabled_tactics: simp norm_num field_simp
---

# Intro

An event has at most $|\Omega|$ outcomes, so $\mathbb{P}[A] \le 1$.

```
div_le_one_of_le₀ : a ≤ b → 0 ≤ b → a / b ≤ 1
```

After `apply div_le_one_of_le₀`, two goals remain: numerator at most denominator, and
denominator nonnegative.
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

/-- Proved in an earlier level. -/
lemma prob_nonneg {Ω : Type} [Fintype Ω] (A : Finset Ω) : 0 ≤ prob A := by
  unfold prob
  positivity

/-- For every event $A$, $\mathbb{P}[A] \le 1$. -/
theorem probability_le_one {Ω : Type} [Fintype Ω] (A : Finset Ω) : prob A ≤ 1 := by
  hint "Look inside `prob`: when is a fraction at most `1`?"
  hint (hidden := true) "Try `unfold prob`, then `apply div_le_one_of_le₀`."
  unfold prob
  apply div_le_one_of_le₀
  · hint "This is `Finset.card_le_univ A`, with casts to `ℚ`."
    hint (hidden := true) "Try `exact_mod_cast Finset.card_le_univ A`."
    exact_mod_cast Finset.card_le_univ A
  · hint "The denominator is a cast of a natural number."
    hint (hidden := true) "Try `positivity`."
    positivity

/-!
# On paper
Let $A$ be an event. Since $A \subseteq \Omega$, we have $|A| \le |\Omega|$. Dividing both sides by the positive number $|\Omega|$ gives $\mathbb{P}[A] = |A| / |\Omega| \le 1$.
-/
