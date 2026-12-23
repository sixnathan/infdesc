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
id: inductive-sets.unfolding
title: Unfolding a recursive definition
new_definitions: BTree.nodes
disabled_tactics: simp decide norm_num tauto constructor rfl
---

# Intro

For an unknown tree, `rfl` cannot compute. Rewrite with the defining equations instead:
rewriting with a definition's name uses whichever of its equations matches first in the goal.

New here, the number of internal nodes:

```
def nodes : BTree → ℕ
  | leaf => 0
  | node l r => nodes l + nodes r + 1
```
-/

/-- Binary trees: a tree is either a leaf, or a node with a left and a right subtree. -/
inductive BTree where
  | leaf : BTree
  | node : BTree → BTree → BTree

/-- The number of leaves of a tree. -/
def BTree.leaves : BTree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

/-- The number of (internal) nodes of a tree. -/
def BTree.nodes : BTree → ℕ
  | .leaf => 0
  | .node l r => nodes l + nodes r + 1


open BTree

/-- For every tree $t$, `(node t leaf).nodes = t.nodes + 1`. -/
theorem inductive_sets_unfolding (t : BTree) : (node t leaf).nodes = t.nodes + 1 := by
  hint "`rfl` can't compute with an unknown `t`. What do the equations of `nodes` say?"
  hint (hidden := true) "Unfold the outer node. Try `rw [BTree.nodes]`."
  rw [BTree.nodes]
  hint "Now `leaf.nodes` appears. Unfold once more."
  hint (hidden := true) "Try `rw [BTree.nodes]`."
  rw [BTree.nodes]

/-!
# On paper
No induction is needed: the tree $\mathrm{node}(t, \mathrm{leaf})$ is built by a constructor, so the defining equations apply directly. By the node equation and then the leaf equation $\mathrm{nodes}(\mathrm{leaf}) = 0$,
$$\mathrm{nodes}(\mathrm{node}(t, \mathrm{leaf})) = \mathrm{nodes}(t) + \mathrm{nodes}(\mathrm{leaf}) + 1 = \mathrm{nodes}(t) + 0 + 1 = \mathrm{nodes}(t) + 1.$$
-/
