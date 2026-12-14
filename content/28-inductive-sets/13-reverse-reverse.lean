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
id: inductive-sets.reverse-reverse
title: "Boss: reversing twice"
new_theorems: MyList.reverse_append
disabled_tactics: simp decide norm_num
---

# Intro

Reversing a list twice gives back the list. It sounds obvious, but the proof uses everything built so far.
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

/-- A list in reverse order. -/
def MyList.reverse {α : Type} : MyList α → MyList α
  | .nil => .nil
  | .cons x xs => append (reverse xs) (.cons x .nil)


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

/-- Proved in an earlier level. -/
lemma MyList.append_assoc {α : Type} (xs ys zs : MyList α) :
    (xs.append ys).append zs = xs.append (ys.append zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [MyList.append, MyList.append, MyList.append, ih]

/-- Proved in an earlier level. -/
lemma MyList.reverse_append {α : Type} (xs ys : MyList α) :
    (xs.append ys).reverse = ys.reverse.append xs.reverse := by
  induction xs with
  | nil => rw [MyList.append, MyList.reverse, MyList.append_nil]
  | cons x xs ih => rw [MyList.append, MyList.reverse, MyList.reverse, ih, MyList.append_assoc]

/-- Reversing a list twice gives the original list. -/
theorem inductive_sets_reverse_reverse {α : Type} (xs : MyList α) : xs.reverse.reverse = xs := by
  hint "Which list should you induct on? Where do the functions recurse?"
  hint (hidden := true) "Try `induction xs with`."
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    hint "The inner `reverse` unfolds to an `append`. Which inventory item handles that?"
    hint (hidden := true) "Unfold, split with `MyList.reverse_append`, then use the hypothesis."
    hint (hidden := true) "Try `rw [MyList.reverse, MyList.reverse_append, {ih}]`."
    rw [MyList.reverse, MyList.reverse_append, ih]
    hint "The left side computes without knowing anything about `xs`."
    hint (hidden := true) "Lean computes it. Try `rfl`."
    rfl

/-!
# Conclusion

Lean's own `ℕ` and `List`, and the structures of Mathlib, are inductive types like these. Their facts are proved by the same structural induction.

# On paper
Write $\mathrm{rev}$ for reverse, $⧺$ for append and $[x]$ for $\mathrm{cons}(x, \mathrm{nil})$. By structural induction on $u$.

*Nil.* $\mathrm{rev}(\mathrm{rev}(\mathrm{nil})) = \mathrm{rev}(\mathrm{nil}) = \mathrm{nil}$.

*Cons.* Let $u = \mathrm{cons}(x, w)$ and assume $\mathrm{rev}(\mathrm{rev}(w)) = w$. By the previous result, $\mathrm{rev}(a ⧺ b) = \mathrm{rev}(b) ⧺ \mathrm{rev}(a)$, so
$$\mathrm{rev}(\mathrm{rev}(u)) = \mathrm{rev}(\mathrm{rev}(w) ⧺ [x]) = \mathrm{rev}([x]) ⧺ \mathrm{rev}(\mathrm{rev}(w)) = [x] ⧺ w = \mathrm{cons}(x, w).$$
Here $\mathrm{rev}([x]) = \mathrm{nil} ⧺ [x] = [x]$ and $[x] ⧺ w = \mathrm{cons}(x, \mathrm{nil} ⧺ w) = \mathrm{cons}(x, w)$.
-/
