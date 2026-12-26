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
id: gym-book-3.complement-parity
title: "When does complementing swap parity?"
difficulty: 2
tags: combinatorics involutions parity
needs: counting
---

# Intro
Here "$r$ swaps parity" means $|X \setminus U|$ and $|U|$ have different parities for every $U \subseteq X$.
-/

/-- Let $X$ be finite. The involution $r(U) = X \setminus U$ on $\mathcal{P}(X)$ swaps parity if and only if $|X|$ is odd. (Book, Exercise 8.2.19) -/
theorem book3_complement_parity {α : Type} [DecidableEq α] (X : Finset α) :
    (∀ U ⊆ X, (X \ U).card % 2 ≠ U.card % 2) ↔ X.card % 2 = 1 := by
  hint (hidden := true) "$|X \\setminus U| + |U| = |X|$. Two numbers with sum $|X|$ always have different parities iff $|X|$ is odd; for the forward direction take $U = \\varnothing$."
  hint (hidden := true) "`Finset.card_sdiff_of_subset hU` and `Finset.card_le_card hU`, then `omega`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro h
    have := h ∅ (Finset.empty_subset X)
    rw [Finset.sdiff_empty, Finset.card_empty] at this
    omega
  · intro h U hU
    rw [Finset.card_sdiff_of_subset hU]
    have := Finset.card_le_card hU
    omega

/-!
# On paper
For $U \subseteq X$, $|X \setminus U| = |X| - |U|$. If $|X|$ is odd, then $|X| - |U|$ and $|U|$ add up to an odd number, so they
have different parities. Conversely, if $r$ swaps parity, take $U = \varnothing$: then $|X| = |X \setminus \varnothing|$ has a
parity different from $|\varnothing| = 0$, so $|X|$ is odd.
-/
