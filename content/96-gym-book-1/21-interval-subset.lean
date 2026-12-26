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
id: gym-book-1.interval-subset
title: "When one interval contains another"
difficulty: 2
tags: sets intervals
needs: sets numbers
goal_form: intro hab
---

# Intro

`Set.Ico a b` is $[a, b)$ and `Set.Ioc c d` is $(c, d]$. (The book also assumes $c < d$; it is not needed.)
-/

/-- Let $a, b, c, d \in \mathbb{R}$ with $a < b$. Then $[a, b) \subseteq (c, d]$ if and only if $a > c$ and $b \le d$. (Book, Exercise 2.1.10) -/
theorem book1_interval_subset (a b c d : ℝ) :
    a < b → (Set.Ico a b ⊆ Set.Ioc c d ↔ a > c ∧ b ≤ d) := by
  hint (hidden := true) "Try `intro hab`."
  intro hab
  hint (hidden := true) "($\\Rightarrow$) $a \\in [a, b)$ gives $c < a \\le d$. If $b > d$, the midpoint of $d$ and $b$ is in $[a, b)$ but not in $(c, d]$."
  hint (hidden := true) "Membership in an interval is a pair of inequalities: `⟨_, _⟩` builds it and `.1`, `.2` take it apart."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    have ha : a ∈ Set.Ioc c d := h ⟨le_refl a, hab⟩
    refine ⟨ha.1, ?_⟩
    by_contra hbd
    push Not at hbd
    have ht := h (show (d + b) / 2 ∈ Set.Ico a b from ⟨by linarith [ha.2], by linarith⟩)
    linarith [ht.2]
  · rintro ⟨hca, hbd⟩ x ⟨hx1, hx2⟩
    exact ⟨by linarith, by linarith⟩

/-!
# On paper
($\Rightarrow$) Since $a < b$, $a \in [a, b) \subseteq (c, d]$, so $c < a \le d$. Suppose $b > d$, and let $t = \frac{d + b}{2}$. Then $t > d \ge a$ and $t < b$, so $t \in [a, b)$; but $t > d$, so $t \notin (c, d]$, a contradiction. Hence $b \le d$.

($\Leftarrow$) If $c < a$ and $b \le d$, any $x$ with $a \le x < b$ satisfies $c < a \le x$ and $x < b \le d$, so $x \in (c, d]$.
-/
