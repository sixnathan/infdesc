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
id: inductive-sets.mirror
title: Mirror, mirror
new_definitions: BTree.mirror
disabled_tactics: simp decide norm_num
---

# Intro

The mirror image swaps left and right at every node.

```
def mirror : BTree → BTree
  | leaf => leaf
  | node l r => node (mirror r) (mirror l)
```

Mirroring twice should give back the tree.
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


open BTree

/-- Mirroring a tree twice gives the original tree. -/
theorem inductive_sets_mirror (t : BTree) : t.mirror.mirror = t := by
  hint "How do you prove something about every tree?"
  hint (hidden := true) "Try `induction t with`."
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    hint "Unfold the definitions until the induction hypotheses apply."
    hint (hidden := true) "Unfold `mirror` twice, inner first, then use both hypotheses."
    hint (hidden := true) "Try `rw [BTree.mirror, BTree.mirror, {ihl}, {ihr}]`."
    rw [BTree.mirror, BTree.mirror, ihl, ihr]

/-!
# Conclusion

So `mirror` is an involution, and hence a bijection from trees to trees.

# On paper
By structural induction on $t$.

*Leaf.* $\mathrm{mirror}(\mathrm{mirror}(\mathrm{leaf})) = \mathrm{mirror}(\mathrm{leaf}) = \mathrm{leaf}$.

*Node.* Let $t = \mathrm{node}(l, r)$ and assume $\mathrm{mirror}(\mathrm{mirror}(l)) = l$ and $\mathrm{mirror}(\mathrm{mirror}(r)) = r$. Applying the node equation twice and then the hypotheses,
$$\mathrm{mirror}(\mathrm{mirror}(t)) = \mathrm{mirror}(\mathrm{node}(\mathrm{mirror}(r), \mathrm{mirror}(l))) = \mathrm{node}(\mathrm{mirror}(\mathrm{mirror}(l)), \mathrm{mirror}(\mathrm{mirror}(r))) = \mathrm{node}(l, r).$$
-/
