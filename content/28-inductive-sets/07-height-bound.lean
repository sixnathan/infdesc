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
id: inductive-sets.height-bound
title: A tree is not too bushy
new_theorems: Nat.pow_le_pow_right
disabled_tactics: simp decide norm_num
---

# Intro

A tree of height $h$ has at most $2^h - 1$ nodes, since each level at most doubles. Without subtraction:
$$\mathrm{nodes}(t) + 1 \le 2^{\mathrm{height}(t)}.$$

```
Nat.pow_le_pow_right : 0 < b → n ≤ m → b ^ n ≤ b ^ m
```

`omega` treats `2 ^ k` as an opaque number. To rewrite with an equation you haven't stated, put `show` inline:

```
rw [show x + x = 2 * x by ring]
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

/-- The mirror image of a tree: swap left and right everywhere. -/
def BTree.mirror : BTree → BTree
  | .leaf => .leaf
  | .node l r => .node (mirror r) (mirror l)

/-- The height of a tree: the length of its longest branch. -/
def BTree.height : BTree → ℕ
  | .leaf => 0
  | .node l r => max (height l) (height r) + 1


open BTree

/-- A binary tree of height $h$ has fewer than $2^h$ nodes. -/
theorem inductive_sets_height_bound (t : BTree) : t.nodes + 1 ≤ 2 ^ t.height := by
  hint "How do you prove something about every tree?"
  hint (hidden := true) "Try `induction t with`."
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    hint "Plan: compare each `2 ^ height` with `2 ^ max …`. Unfold first."
    hint (hidden := true) "Unfold `height` and `nodes`."
    hint (hidden := true) "Try `rw [BTree.height, BTree.nodes]`."
    rw [BTree.height, BTree.nodes]
    hint "`omega` can't see inside `2 ^ (max … + 1)`. Make it a double."
    hint (hidden := true) "It equals `2 * 2 ^ max …`, by `ring`."
    hint (hidden := true) "Try `rw [show 2 ^ (max l.height r.height + 1) = 2 * 2 ^ max l.height r.height by ring]`."
    rw [show 2 ^ (max l.height r.height + 1) = 2 * 2 ^ max l.height r.height by ring]
    hint "Now compare `2 ^ l.height` with `2 ^ max l.height r.height`."
    hint (hidden := true) "Use `Nat.pow_le_pow_right`. `omega` proves both hypotheses."
    hint (hidden := true) "Try `have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
    Nat.pow_le_pow_right (by omega) (by omega)`."
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (by omega)
    hint "And the same for `r`."
    hint (hidden := true) "Try `have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
    Nat.pow_le_pow_right (by omega) (by omega)`."
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (by omega)
    hint "Everything is in place."
    hint (hidden := true) "Try `omega`."
    omega

/-!
# Conclusion

This bound is why balanced trees are efficient: $n$ items fit in a tree of height about $\log_2 n$.

# On paper
We prove $\mathrm{nodes}(t) + 1 \le 2^{\mathrm{height}(t)}$ by structural induction on $t$.

*Leaf.* $0 + 1 = 1 = 2^0$.

*Node.* Let $t = \mathrm{node}(l, r)$, assume the claim for $l$ and $r$, and let $m = \max(\mathrm{height}(l), \mathrm{height}(r))$. Since $k \mapsto 2^k$ is increasing, $2^{\mathrm{height}(l)} \le 2^m$ and $2^{\mathrm{height}(r)} \le 2^m$. Therefore
$$\mathrm{nodes}(t) + 1 = (\mathrm{nodes}(l) + 1) + (\mathrm{nodes}(r) + 1) \le 2^{\mathrm{height}(l)} + 2^{\mathrm{height}(r)} \le 2^m + 2^m = 2^{m+1} = 2^{\mathrm{height}(t)}.$$
-/
