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
id: gym-counting.crowded-month
title: A crowded month
difficulty: 3
tags: pigeonhole finite-sets
needs: counting
---
-/

open Finset

/-- If 25 people each have a birth month $f(i) \in [12]$, some month is shared by at least 3 of them. -/
theorem gym_crowded_month (f : Fin 25 → Fin 12) :
    ∃ m, 2 < (univ.filter (fun i => f i = m)).card := by
  hint (hidden := true) "Suppose every month has at most 2 people. The month sizes add up to 25, but also to at most $12 \\cdot 2$. Two library facts: `Finset.card_eq_sum_card_fiberwise : (∀ x ∈ s, f x ∈ t) → s.card = ∑ b ∈ t, (s.filter (fun a => f a = b)).card` and `Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i`."
  hint (hidden := true) "After `by_contra h` and `push Not at h`, record `card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun i _ => mem_univ _)`, with the types of the two `univ`s given."
  hint (hidden := true) "Try `by_contra h`."
  by_contra h
  push Not at h
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 25)))
    (t := (univ : Finset (Fin 12))) (f := f) (fun i _ => mem_univ _)
  have h2 : ∑ m ∈ (univ : Finset (Fin 12)), (univ.filter (fun i => f i = m)).card
      ≤ ∑ m ∈ (univ : Finset (Fin 12)), 2 :=
    sum_le_sum (fun m _ => h m)
  rw [sum_const, smul_eq_mul] at h2
  simp only [card_univ, Fintype.card_fin] at h1 h2
  omega

/-!
# On paper
For each month $m$ let $c_m$ be the number of people born in $m$. Every person is born in exactly
one month, so $\sum_{m} c_m = 25$. If every $c_m \le 2$, then $\sum_m c_m \le 12 \cdot 2 = 24 < 25$,
a contradiction. So some $c_m \ge 3$. In general, $N$ objects in $k$ boxes put at least
$\lceil N/k \rceil$ in some box.
-/
