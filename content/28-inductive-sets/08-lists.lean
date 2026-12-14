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

A list with entries from `α` is empty, or an entry in front of a list.

```
inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α
```

`length` and `append` recurse on the first list:

```
def length : MyList α → ℕ
  | nil => 0
  | cons _ xs => length xs + 1

def append : MyList α → MyList α → MyList α
  | nil, ys => ys
  | cons x xs, ys => cons x (append xs ys)
```

Induction on a list has the cases `| nil => ...` and `| cons x xs ih => ...`.

> Lean's own `List` works the same way. This copy proves nothing for you.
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
  hint "Which list should you induct on? Which argument does `append` recurse on?"
  hint (hidden := true) "It recurses on the first. Try `induction xs with`."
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

Now in your inventory as `MyList.length_append`.

# On paper
Write $u ⧺ v$ for $\mathrm{append}(u, v)$. We prove $\mathrm{length}(u ⧺ v) = \mathrm{length}(u) + \mathrm{length}(v)$ by structural induction on $u$, since $⧺$ is defined by recursion on its first argument.

*Nil.* $\mathrm{length}(\mathrm{nil} ⧺ v) = \mathrm{length}(v) = 0 + \mathrm{length}(v)$.

*Cons.* Let $u = \mathrm{cons}(x, w)$ and assume the claim for $w$. Then
$$\mathrm{length}(\mathrm{cons}(x, w) ⧺ v) = \mathrm{length}(\mathrm{cons}(x, w ⧺ v)) = \mathrm{length}(w ⧺ v) + 1 = \mathrm{length}(w) + \mathrm{length}(v) + 1,$$
which is $\mathrm{length}(u) + \mathrm{length}(v)$, as $\mathrm{length}(u) = \mathrm{length}(w) + 1$.
-/
