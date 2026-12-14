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

To prove something about every tree, use *structural induction*: prove it for `leaf`, and prove it for `node l r` assuming it for `l` and for `r`.

```
induction s with
| leaf => ...
| node a b iha ihb => ...
```

gives one case per constructor, with an induction hypothesis per subtree.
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
  hint (hidden := true) "Try `induction t with`, cases `leaf` and `node l r ihl ihr`."
  induction t with
  | leaf =>
    hint "For a leaf both sides are concrete numbers."
    hint (hidden := true) "Both sides compute. Try `rfl`."
    rfl
  | node l r ihl ihr =>
    hint "Unfold both sides on the node. Where do `{ihl}` and `{ihr}` fit?"
    hint (hidden := true) "Unfold `leaves` and `nodes`, then rewrite with both hypotheses."
    hint (hidden := true) "Try `rw [BTree.leaves, BTree.nodes, {ihl}, {ihr}]`, then `ring`."
    rw [BTree.leaves, BTree.nodes, ihl, ihr]
    ring

/-!
# Conclusion

On paper: a leaf has $1 = 0 + 1$, and a node has $(\mathrm{nodes}(l) + 1) + (\mathrm{nodes}(r) + 1)$ leaves, one more than its nodes. The Lean proof is the same.

# On paper
By structural induction on $t$.

*Leaf.* $\mathrm{leaves}(\mathrm{leaf}) = 1 = 0 + 1 = \mathrm{nodes}(\mathrm{leaf}) + 1$.

*Node.* Let $t = \mathrm{node}(l, r)$ and assume the claim for $l$ and for $r$. Then
$$\mathrm{leaves}(t) = \mathrm{leaves}(l) + \mathrm{leaves}(r) = (\mathrm{nodes}(l) + 1) + (\mathrm{nodes}(r) + 1) = (\mathrm{nodes}(l) + \mathrm{nodes}(r) + 1) + 1 = \mathrm{nodes}(t) + 1.$$
-/
