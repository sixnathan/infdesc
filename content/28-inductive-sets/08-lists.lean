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
id: inductive-sets.lists
title: Lists
new_definitions: MyList MyList.length MyList.append
disabled_tactics: simp decide norm_num
---

# Intro

Our second inductive type: lists with entries from a type `α`.

    inductive MyList (α : Type) where
      | nil : MyList α
      | cons : α → MyList α → MyList α

A list is empty (`nil`) or an entry `x` in front of a list `xs` (`cons x xs`). Two recursive
functions:

    def length : MyList α → ℕ
      | nil => 0
      | cons _ xs => length xs + 1

    def append : MyList α → MyList α → MyList α
      | nil, ys => ys
      | cons x xs, ys => cons x (append xs ys)

(Lean's built-in `List` works the same way; we use our own copy so that nothing is proved for
us.) Induction on a list has the cases `| nil => ...` and `| cons x xs ih => ...`.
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


/-- The length of $xs$ followed by $ys$ is the sum of the lengths. -/
theorem inductive_sets_lists {α : Type} (xs ys : MyList α) : (xs.append ys).length = xs.length + ys.length := by
  hint "Which list should you induct on? Look at which argument `append` recurses on."
  hint (hidden := true) "`append` recurses on its *first* argument, so induct on `xs`: the cases
  are `| nil => ...` and `| cons x xs ih => ...`."
  induction xs with
  | nil =>
    hint "Use the defining equations for `nil`."
    hint (hidden := true) "Unfold `append` and `length` on `nil`, then `ring`."
    hint (hidden := true) "Try `rw [MyList.append, MyList.length]` and then `ring`."
    rw [MyList.append, MyList.length]
    ring
  | cons x xs ih =>
    hint "Unfold the definitions until `{ih}` applies."
    hint (hidden := true) "Unfold `append`, then `length` twice, and use `{ih}`."
    hint (hidden := true) "Try `rw [MyList.append, MyList.length, MyList.length, {ih}]` and then `ring`."
    rw [MyList.append, MyList.length, MyList.length, ih]
    ring

/-!
# Conclusion

This result is now in your inventory as `MyList.length_append`.
-/
