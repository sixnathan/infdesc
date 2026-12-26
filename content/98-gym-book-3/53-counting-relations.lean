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
tags: counting
disabled_tactics: simp norm_num
needs: counting
---

# Intro
A relation from $A$ to $B$ is identified with its graph, a subset of $A \times B$.
-/

/-- If $|A| = m$ and $|B| = n$, there are $2^{mn}$ relations from $A$ to $B$. (Book, Exercise 8.E.4) -/
theorem book3_counting_relations {α β : Type} (A : Finset α) (B : Finset β) :
    (A ×ˢ B).powerset.card = 2 ^ (A.card * B.card) := by
  hint (hidden := true) "Relations are subsets of $A \\times B$. How many elements has $A \\times B$, and how many subsets has a set with $k$ elements?"
  hint (hidden := true) "`Finset.card_powerset` and `Finset.card_product`."
  hint (hidden := true) "Try `rw [Finset.card_powerset, Finset.card_product]`."
  rw [Finset.card_powerset, Finset.card_product]

/-!
# On paper
A relation from $A$ to $B$ is determined by its graph $G \subseteq A \times B$, and every subset is the graph of a relation. By the
multiplication principle $|A \times B| = mn$, and a set of size $k$ has $2^k$ subsets (each element is in or out). So there
are $2^{mn}$ relations.
-/
