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
id: inductive-sets.mirror-leaves
title: Mirroring keeps the leaves
disabled_tactics: simp decide norm_num
---

# Intro

Mirroring rearranges a tree but adds and removes nothing, so it keeps the number of leaves.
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

/-- A tree and its mirror image have the same number of leaves. -/
theorem inductive_sets_mirror_leaves (t : BTree) : t.mirror.leaves = t.leaves := by
  hint "How do you prove something about every tree?"
  hint (hidden := true) "Try `induction t with`."
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    hint "Unfold the definitions until the induction hypotheses apply. What is left?"
    hint (hidden := true) "Unfold `mirror`, then `leaves` twice. `ring` fixes the order."
    hint (hidden := true) "Try `rw [BTree.mirror, BTree.leaves, BTree.leaves, {ihl}, {ihr}]`, then `ring`."
    rw [BTree.mirror, BTree.leaves, BTree.leaves, ihl, ihr]
    ring

/-!
# Conclusion

The same proof works for `nodes`, or for any count whose node equation is symmetric in `l` and `r`.

# On paper
By structural induction on $t$.

*Leaf.* $\mathrm{mirror}(\mathrm{leaf}) = \mathrm{leaf}$, so both sides are $1$.

*Node.* Let $t = \mathrm{node}(l, r)$ and assume the claim for $l$ and $r$. Then
$$\mathrm{leaves}(\mathrm{mirror}(t)) = \mathrm{leaves}(\mathrm{node}(\mathrm{mirror}(r), \mathrm{mirror}(l))) = \mathrm{leaves}(\mathrm{mirror}(r)) + \mathrm{leaves}(\mathrm{mirror}(l)) = \mathrm{leaves}(r) + \mathrm{leaves}(l),$$
which equals $\mathrm{leaves}(l) + \mathrm{leaves}(r) = \mathrm{leaves}(t)$ by commutativity of addition.
-/
