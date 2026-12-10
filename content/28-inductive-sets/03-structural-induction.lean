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
id: inductive-sets.structural-induction
title: Structural induction
disabled_tactics: simp decide norm_num
---

# Intro

How do we prove something about *every* tree? By **structural induction**, the principle that
comes with every inductive definition:

* prove it for `leaf`;
* prove it for `node l r`, assuming it holds for `l` and for `r`.

Since every tree is built by these rules, that covers all trees. The `induction` tactic works for
any inductive type:

    induction t with
    | leaf => ...
    | node l r ihl ihr => ...

In the second case you get two induction hypotheses, one per subtree.

Prove that a tree always has one more leaf than it has nodes.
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

/-- Every binary tree has one more leaf than node. -/
theorem inductive_sets_structural_induction (t : BTree) : t.leaves = t.nodes + 1 := by
  hint "You need a statement about *every* tree."
  hint (hidden := true) "Use structural induction on `t`."
  hint (hidden := true) "Type `induction t with`, then `| leaf => ...` and `| node l r ihl ihr => ...`."
  induction t with
  | leaf =>
    hint "For a leaf both sides are concrete numbers."
    hint (hidden := true) "Both sides compute: `rfl`."
    rfl
  | node l r ihl ihr =>
    hint "Express `(node l r).leaves` and `(node l r).nodes` through `l` and `r`. Where do `{ihl}`
    and `{ihr}` come in?"
    hint (hidden := true) "Unfold `leaves` and `nodes` on the node, then use both induction
    hypotheses."
    hint (hidden := true) "Try `rw [BTree.leaves, BTree.nodes, {ihl}, {ihr}]`, then `ring`."
    rw [BTree.leaves, BTree.nodes, ihl, ihr]
    ring

/-!
# Conclusion

On paper: a leaf has $1 = 0 + 1$. A node over $l$ and $r$ has
$(\mathrm{nodes}(l) + 1) + (\mathrm{nodes}(r) + 1) = (\mathrm{nodes}(l) + \mathrm{nodes}(r) + 1) + 1$
leaves. The Lean proof follows that exactly.
-/
