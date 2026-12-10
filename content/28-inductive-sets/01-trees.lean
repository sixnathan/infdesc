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
id: inductive-sets.trees
title: Binary trees
new_definitions: BTree BTree.leaves
disabled_tactics: simp decide norm_num
---

# Intro

An **inductively defined set** is built from some starting elements by rules that make new
elements out of old ones, and contains nothing else. You have met one already: $\mathbb{N}$ is
built from $0$ by the rule $n \mapsto n + 1$.

In Lean, inductively defined sets are **inductive types**. The definitions at the top of this
level include binary trees:

    inductive BTree where
      | leaf : BTree
      | node : BTree → BTree → BTree

A tree is either a `leaf`, or a `node l r` built from two smaller trees `l` and `r`. For example
`node leaf (node leaf leaf)` is a node whose left child is a leaf and whose right child is a node
with two leaves.

Functions out of an inductive type are defined by **structural recursion**: one equation per
constructor, and the equation for `node l r` may use the values on `l` and `r`. The number of
leaves:

    def leaves : BTree → ℕ
      | leaf => 1
      | node l r => leaves l + leaves r

Lean can run such definitions. For a concrete tree, `rfl` asks it to compute both sides.
-/

/-- Binary trees: a tree is either a leaf, or a node with a left and a right subtree. -/
inductive BTree where
  | leaf : BTree
  | node : BTree → BTree → BTree

/-- The number of leaves of a tree. -/
def BTree.leaves : BTree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r


open BTree

/-- The tree `node leaf (node leaf leaf)` has 3 leaves. -/
theorem inductive_sets_trees : (node leaf (node leaf leaf)).leaves = 3 := by
  hint "The left-hand side is a concrete computation."
  hint (hidden := true) "Ask Lean to carry it out with `rfl`."
  rfl

/-!
# Conclusion

`t.leaves` is dot notation for `BTree.leaves t`. Lean unfolded the recursion: $1 + (1 + 1) = 3$.
-/
