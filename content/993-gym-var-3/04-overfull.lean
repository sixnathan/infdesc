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
id: gym-var-3.overfull
title: Overfull
difficulty: 2
tags: pigeonhole counting
family: The pigeonhole principle
needs: counting series
goal_form: intro h f
---
-/

/-- Let $A$ and $B$ be finite sets and $c : B \to \mathbb{N}$. If $|A| > \sum_{b \in B} c(b)$, then for every $f : A \to B$ there is $b \in B$ such that more than $c(b)$ elements $a \in A$ have $f(a) = b$. -/
theorem var3_overfull {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (c : β → ℕ) :
    (∑ b, c b < Fintype.card α) → ∀ (f : α → β), ∃ b, c b < (Finset.univ.filter (fun a => f a = b)).card := by
  hint (hidden := true) "Try `intro h f`."
  intro h f
  hint (hidden := true) "Library facts you may need: `Finset.card_eq_sum_card_fiberwise : Set.MapsTo f s t → s.card = ∑ b ∈ t, (s.filter (fun a => f a = b)).card` and `Finset.card_univ : Finset.univ.card = Fintype.card α`."
  hint (hidden := true) "What would it mean for the conclusion to fail, and what would that say about the size of $A$?"
  hint (hidden := true) "The fibres of $f$ split $A$ into pieces, so $|A|$ is the sum of the sizes of the fibres. Bound each size with `Finset.sum_le_sum`."
  hint (hidden := true) "Try `by_contra hno` and then `push Not at hno`."
  by_contra hno
  push Not at hno
  hint (hidden := true) "Try `have hcount : Fintype.card α = ∑ b, (Finset.univ.filter (fun a => f a = b)).card`, starting with `rw [← Finset.card_univ]`."
  have hcount : Fintype.card α = ∑ b, (Finset.univ.filter (fun a => f a = b)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun a _ => by simp)
  have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hno b)
  omega

/-!
# Conclusion
The same principle with arbitrary sets and a capacity for each box. All capacities $1$ gives the version used in the last three problems. The real content is that the sizes of the fibres add up to $|A|$.

# On paper
Suppose the conclusion fails for some $f : A \to B$. For $b \in B$ let $A_b = \{a \in A \mid f(a) = b\}$; then $|A_b| \le c(b)$ for every $b \in B$.

The sets $A_b$ are pairwise disjoint, because $f(a)$ has only one value, and their union is $A$, because each $a \in A$ lies in $A_{f(a)}$. By the addition principle,
$$|A| = \sum_{b \in B} |A_b| \le \sum_{b \in B} c(b) < |A|,$$
a contradiction. So for every $f$ some $b$ has $|A_b| > c(b)$.

With $c(b) = 1$ for all $b$ this says: if $|A| > |B|$, then no $f : A \to B$ is injective. With $c(b) = k$ for all $b$: if $|A| > k|B|$, some value is taken at least $k + 1$ times.
-/
