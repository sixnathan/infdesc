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

A tree of height $h$ has at most $2^h - 1$ nodes: each level can at most double. In a form
without subtraction:
$$\mathrm{nodes}(t) + 1 \le 2^{\mathrm{height}(t)}.$$

In the inductive step, set $m = \max(\mathrm{height}(l), \mathrm{height}(r))$. Both $2^{\mathrm{height}(l)}$
and $2^{\mathrm{height}(r)}$ are at most $2^m$, and $2^{m+1} = 2 \cdot 2^m$. Lemmas:

* `Nat.pow_le_pow_right : 0 < b → n ≤ m → b ^ n ≤ b ^ m`;
* the facts `l.height ≤ max l.height r.height` (and the same for `r`), which `omega` proves.

Once these facts are hypotheses, `omega` can combine them. It treats `2 ^ m` as an opaque
number, so first rewrite `2 ^ (m + 1)` as `2 * 2 ^ m` with
`rw [show 2 ^ (max l.height r.height + 1) = 2 * 2 ^ max l.height r.height by ring]`.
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
  hint "Induct on `t`."
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    hint "Unfold `height` and `nodes`."
    rw [BTree.height, BTree.nodes]
    hint "Rewrite `2 ^ (m + 1)` as `2 * 2 ^ m`."
    hint (hidden := true) "Try `rw [show 2 ^ (max l.height r.height + 1) = 2 * 2 ^ max l.height r.height by ring]`."
    rw [show 2 ^ (max l.height r.height + 1) = 2 * 2 ^ max l.height r.height by ring]
    hint "Now compare `2 ^ l.height` with `2 ^ max l.height r.height`."
    hint (hidden := true) "Try `have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
    Nat.pow_le_pow_right (by omega) (by omega)`."
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (by omega)
    hint "And the same for `r`."
    hint (hidden := true) "Try `have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
    Nat.pow_le_pow_right (by omega) (by omega)`."
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by omega) (by omega)
    hint "Everything is in place for `omega`."
    omega

/-!
# Conclusion

This bound is why balanced trees are efficient data structures: $n$ items fit in a tree of
height about $\log_2 n$.
-/
