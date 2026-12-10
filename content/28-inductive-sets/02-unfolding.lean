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
disabled_tactics: simp decide norm_num
---

# Intro

For trees with unknown parts, `rfl` is not the right tool. Instead, rewrite with the defining
equations. `rw [BTree.leaves]` rewrites with whichever equation of `leaves` fits the first
match in the goal: `leaf.leaves = 1` or `(node l r).leaves = l.leaves + r.leaves`.

Also new is the number of nodes (the internal vertices, not counting leaves):

    def nodes : BTree → ℕ
      | leaf => 0
      | node l r => nodes l + nodes r + 1

Here the tree `t` is arbitrary.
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
  hint "`rfl` won't help with an unknown `t`. What do the defining equations of `nodes` say?"
  hint (hidden := true) "Unfold `nodes` on the outer node: `rw [BTree.nodes]`."
  rw [BTree.nodes]
  hint "Now `leaf.nodes` appears. Unfold once more."
  hint (hidden := true) "Try `rw [BTree.nodes]`."
  rw [BTree.nodes]

/-!
# Conclusion

Each `rw [BTree.nodes]` used one defining equation. Lean picked the equation that matched.
-/
