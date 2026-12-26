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
id: gym-var-4.only-upper-bounds
title: "Only upper bounds"
family: The largest point that moves up
difficulty: 3
tags: orders fixed-points suprema monotone
needs: orders
goal_form: intro hsup f hf
---

# Intro

The hypothesis `hsup` gives every subset `S` a least upper bound `a`: an upper bound of `S` (`x ≤ a` for all `x ∈ S`) with `a ≤ b` for every upper bound `b` of `S`.
-/

/-- Let $(P, \le)$ be a partially ordered set in which every subset has a least upper bound, and $f : P \to P$ monotone. Then $f$ has a fixed point $p$ that lies above every $q$ with $q \le f(q)$; in particular, $p$ is the greatest fixed point of $f$. -/
theorem gym_var_4_only_upper_bounds {P : Type} [PartialOrder P] :
    (∀ S : Set P, ∃ a, (∀ x ∈ S, x ≤ a) ∧ ∀ b, (∀ x ∈ S, x ≤ b) → a ≤ b) → ∀ (f : P → P), (∀ x y, x ≤ y → f x ≤ f y) → ∃ p, f p = p ∧ ∀ q, q ≤ f q → q ≤ p := by
  hint (hidden := true) "Try `intro hsup f hf`."
  intro hsup f hf
  hint (hidden := true) "The last condition nearly tells you which subset to apply `hsup` to."
  hint (hidden := true) "Let $p$ be the least upper bound of $\\{q : q ≤ f(q)\\}$. Show $p ≤ f(p)$, and then use this inequality once more."
  hint (hidden := true) "$f(p)$ is an upper bound: for $q ≤ f(q)$ we have $q ≤ p$, so $q ≤ f(q) ≤ f(p)$."
  hint (hidden := true) "Try `obtain ⟨p, hup, hleast⟩ := hsup {q | q ≤ f q}`."
  obtain ⟨p, hup, hleast⟩ := hsup {q | q ≤ f q}
  have h1 : p ≤ f p := by
    apply hleast
    intro q hq
    exact le_trans hq (hf q p (hup q hq))
  have h2 : f p ≤ p := hup (f p) (hf p (f p) h1)
  exact ⟨p, le_antisymm h2 h1, fun q hq => hup q hq⟩

/-!
# Conclusion
Shorter than every special case, since only the idea is left. Subsets of $A$ and the interval $[0,1]$ are instances; so is $\{0, \dots, n\}$. No meets, no linearity, no continuity: only suprema. This is the Knaster–Tarski theorem.

# On paper
Let $Q = \{q \in P : q \le f(q)\}$, and let $p$ be its least upper bound.

*$p \le f(p)$.* Let $q \in Q$. Then $q \le p$, so $f(q) \le f(p)$ as $f$ is monotone, and $q \le f(q) \le f(p)$. So $f(p)$ is an upper bound of $Q$. As $p$ is the least upper bound, $p \le f(p)$.

*$f(p) \le p$.* Applying $f$ to $p \le f(p)$ gives $f(p) \le f(f(p))$, that is, $f(p) \in Q$. As $p$ is an upper bound of $Q$, $f(p) \le p$.

By antisymmetry $f(p) = p$. Every $q$ with $q \le f(q)$ lies in $Q$, so $q \le p$. In particular, a fixed point $q$ has $q \le f(q)$, so $q \le p$, and $p$ is the greatest fixed point.
-/
