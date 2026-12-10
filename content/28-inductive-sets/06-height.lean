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
id: inductive-sets.height
title: Height
new_definitions: BTree.height
disabled_tactics: simp decide norm_num
---

# Intro

The **height** of a tree is the length of its longest path from the root down to a leaf:

    def height : BTree → ℕ
      | leaf => 0
      | node l r => max (height l) (height r) + 1

Every step down a longest path passes a node, so the height is at most the number of nodes.

Note that `omega` understands `max` and `min` on natural numbers.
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

/-- The mirror image of a tree: swap left and right everywhere. -/
def BTree.mirror : BTree → BTree
  | .leaf => .leaf
  | .node l r => .node (mirror r) (mirror l)

/-- The height of a tree: the length of its longest branch. -/
def BTree.height : BTree → ℕ
  | .leaf => 0
  | .node l r => max (height l) (height r) + 1


open BTree

/-- The height of a tree is at most its number of nodes. -/
theorem inductive_sets_height (t : BTree) : t.height ≤ t.nodes := by
  hint "How do you prove something about every tree?"
  hint (hidden := true) "Induct on `t`."
  induction t with
  | leaf =>
    hint "Both sides are concrete numbers."
    hint (hidden := true) "Both sides are `0`: `rfl`."
    rfl
  | node l r ihl ihr =>
    hint "Unfold the definitions. The goal then involves `max`, which is no problem for one of
    your tactics."
    hint (hidden := true) "Unfold `height` and `nodes`, then `omega` (it uses `{ihl}` and `{ihr}`
    from the context)."
    hint (hidden := true) "Try `rw [BTree.height, BTree.nodes]` and then `omega`."
    rw [BTree.height, BTree.nodes]
    omega

/-!
# Conclusion

`rfl` proved `0 ≤ 0`: for natural numbers, `≤` is itself defined so that this computes.
-/
