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
id: gym-book-2.nonneg-rationals-no-least
title: Well-ordering fails for ℚ≥0
difficulty: 2
tags: well-ordering true-false
needs: strong-induction sets
---
-/

/-- Not every inhabited subset of $\mathbb{Q}_{\ge 0}$ has a least element. (Book, Exercise 4.E.30) -/
theorem gym_book2_nonneg_rationals_no_least :
    ¬ ∀ S : Set ℚ, (∀ q ∈ S, 0 ≤ q) → S.Nonempty → ∃ m ∈ S, ∀ s ∈ S, m ≤ s := by
  hint (hidden := true) "Consider the positive rationals: $m/2$ is smaller than any positive $m$."
  hint (hidden := true) "Try `intro h` and then `obtain ⟨m, hm, hmin⟩ := h {q | 0 < q} (fun q hq => le_of_lt hq) ⟨1, by norm_num⟩`."
  intro h
  obtain ⟨m, hm, hmin⟩ := h {q | 0 < q} (fun q hq => le_of_lt hq) ⟨1, by norm_num⟩
  have hm' : 0 < m := hm
  have h2 := hmin (m / 2) (show 0 < m / 2 by positivity)
  linarith

/-!
# On paper
False. Let $S = \{q \in \mathbb{Q} \mid q > 0\}$, an inhabited subset of $\mathbb{Q}_{\ge 0}$ (it contains $1$). If $m$ were its least element, then $m/2 \in S$ and $m/2 < m$, a contradiction.
-/
