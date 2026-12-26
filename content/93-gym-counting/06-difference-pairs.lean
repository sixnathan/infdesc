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
id: gym-counting.difference-pairs
title: Pairs with the same difference
difficulty: 1
tags: equivalence-relations
needs: equivalence-relations
---

# Intro

On pairs of naturals, $(a, b) \sim (c, d)$ means $a + d = b + c$: "$a - b = c - d$" without
subtraction. Its classes are the integers.
-/

/-- The relation $(a,b) \sim (c,d) \iff a + d = b + c$ on $\mathbb{N} \times \mathbb{N}$ is an equivalence relation. -/
theorem gym_difference_pairs : Equivalence (fun p q : ℕ × ℕ => p.1 + q.2 = p.2 + q.1) := by
  hint (hidden := true) "Each property is a linear fact about naturals once the hypotheses are in context."
  hint (hidden := true) "Transitivity: add the two equations and cancel the entries of the middle pair."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro p
    omega
  · intro p q h
    omega
  · intro p q r h1 h2
    omega

/-!
# On paper
Reflexive: $a + b = b + a$. Symmetric: if $a + d = b + c$ then $c + b = d + a$, the same equation
reversed. Transitive: suppose $a + d = b + c$ and $c + f = d + e$. Adding,
$a + d + c + f = b + c + d + e$; cancelling $c + d$ gives $a + f = b + e$, so
$(a, b) \sim (e, f)$. Cancellation is valid in $\mathbb{N}$, so no subtraction was needed.
-/
