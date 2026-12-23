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
id: gym-book-3.counting-relations
title: "Counting relations"
difficulty: 1
tags: combinatorics relations
disabled_tactics: simp norm_num
---

# Intro
A relation from $X$ to $Y$ is identified with its graph, a subset of $X \times Y$.
-/

/-- If $|X| = m$ and $|Y| = n$, there are $2^{mn}$ relations from $X$ to $Y$. (Book, Exercise 8.E.4) -/
theorem book3_counting_relations (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (Set (X × Y)) = 2 ^ (Fintype.card X * Fintype.card Y) := by
  hint (hidden := true) "Relations are subsets of $X \\times Y$, which has $mn$ elements, and a set with $k$ elements has $2^k$ subsets."
  hint (hidden := true) "`Fintype.card_set` and `Fintype.card_prod`."
  hint (hidden := true) "Try `rw [Fintype.card_set, Fintype.card_prod]`."
  rw [Fintype.card_set, Fintype.card_prod]

/-!
# On paper
A relation from $X$ to $Y$ is determined by its graph $G \subseteq X \times Y$, and every subset is the graph of a relation. By the
multiplication principle $|X \times Y| = mn$, and a set of size $k$ has $2^k$ subsets (each element is in or out). So there
are $2^{mn}$ relations.
-/
