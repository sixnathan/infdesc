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

The *height* of a tree is the length of a longest path from the root down to a leaf.

```
def height : BTree → ℕ
  | leaf => 0
  | node l r => max (height l) (height r) + 1
```

Each step down such a path passes a node, so the height is at most the number of nodes.

> `omega` understands `max` and `min` on ℕ.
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
  hint (hidden := true) "Try `induction t with`."
  induction t with
  | leaf =>
    hint "Both sides are concrete numbers."
    hint (hidden := true) "Both sides are `0`. Try `rfl`."
    rfl
  | node l r ihl ihr =>
    hint "Unfold the definitions. Which tactic handles `max`?"
    hint (hidden := true) "Unfold both. `omega` uses `{ihl}` and `{ihr}` from context."
    hint (hidden := true) "Try `rw [BTree.height, BTree.nodes]` and then `omega`."
    rw [BTree.height, BTree.nodes]
    omega

/-!
# Conclusion

`rfl` proved `0 ≤ 0`: for natural numbers, `≤` is itself defined so that this computes.

# On paper
By structural induction on $t$.

*Leaf.* $\mathrm{height}(\mathrm{leaf}) = 0 \le 0 = \mathrm{nodes}(\mathrm{leaf})$.

*Node.* Let $t = \mathrm{node}(l, r)$ and assume $\mathrm{height}(l) \le \mathrm{nodes}(l)$ and $\mathrm{height}(r) \le \mathrm{nodes}(r)$. Both heights are then at most $\mathrm{nodes}(l) + \mathrm{nodes}(r)$, so their maximum is too. Hence
$$\mathrm{height}(t) = \max(\mathrm{height}(l), \mathrm{height}(r)) + 1 \le \mathrm{nodes}(l) + \mathrm{nodes}(r) + 1 = \mathrm{nodes}(t).$$
-/
