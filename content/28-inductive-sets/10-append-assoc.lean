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
id: inductive-sets.append-assoc
title: Appending is associative
new_theorems: MyList.append_nil
disabled_tactics: simp decide norm_num
---

# Intro

Joining three lists does not depend on the bracketing:
$$(xs \mathbin{+\!\!+} ys) \mathbin{+\!\!+} zs = xs \mathbin{+\!\!+} (ys \mathbin{+\!\!+} zs).$$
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

/-- Lists with entries in `α`: a list is either empty, or an entry followed by a list. -/
inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α

/-- The number of entries of a list. -/
def MyList.length {α : Type} : MyList α → ℕ
  | .nil => 0
  | .cons _ xs => length xs + 1

/-- Joining two lists, one after the other. -/
def MyList.append {α : Type} : MyList α → MyList α → MyList α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)


/-- Proved in an earlier level. -/
lemma MyList.length_append {α : Type} (xs ys : MyList α) :
    (xs.append ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [MyList.append, MyList.length]; ring
  | cons x xs ih => rw [MyList.append, MyList.length, MyList.length, ih]; ring

/-- Proved in an earlier level. -/
lemma MyList.append_nil {α : Type} (xs : MyList α) : xs.append MyList.nil = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [MyList.append, ih]

/-- `append` is associative. -/
theorem inductive_sets_append_assoc {α : Type} (xs ys zs : MyList α) :
    (xs.append ys).append zs = xs.append (ys.append zs) := by
  hint "Which list should you induct on? Where do the functions recurse?"
  hint (hidden := true) "Try `induction xs with`."
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    hint "Unfold `append` until `{ih}` applies."
    hint (hidden := true) "Three unfoldings: two on the left, one on the right."
    hint (hidden := true) "Try `rw [MyList.append, MyList.append, MyList.append, {ih}]`."
    rw [MyList.append, MyList.append, MyList.append, ih]

/-!
# Conclusion

Now in your inventory as `MyList.append_assoc`.

# On paper
By structural induction on $u$ we show $(u ⧺ v) ⧺ w = u ⧺ (v ⧺ w)$ for all lists $v, w$.

*Nil.* Both sides equal $v ⧺ w$, since $\mathrm{nil} ⧺ y = y$ for every $y$.

*Cons.* Let $u = \mathrm{cons}(x, u')$ and assume the claim for $u'$. Then
$$(\mathrm{cons}(x, u') ⧺ v) ⧺ w = \mathrm{cons}(x, u' ⧺ v) ⧺ w = \mathrm{cons}(x, (u' ⧺ v) ⧺ w) = \mathrm{cons}(x, u' ⧺ (v ⧺ w)) = \mathrm{cons}(x, u') ⧺ (v ⧺ w).$$
-/
