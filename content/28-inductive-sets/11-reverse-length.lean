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
id: inductive-sets.reverse-length
title: Reversing keeps the length
new_theorems: MyList.append_assoc
new_definitions: MyList.reverse
disabled_tactics: simp decide norm_num
---

# Intro

To reverse `cons x xs`, reverse `xs` and put `x` at the end.

```
def reverse : MyList α → MyList α
  | nil => nil
  | cons x xs => append (reverse xs) (cons x nil)
```

Earlier results, such as `MyList.length_append`, are in your inventory.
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

/-- A list and its reverse have the same length. -/
theorem inductive_sets_reverse_length {α : Type} (xs : MyList α) : xs.reverse.length = xs.length := by
  hint "Which list should you induct on? Where do the functions recurse?"
  hint (hidden := true) "Try `induction xs with`."
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    hint "Unfolding `reverse` gives the length of an `append`. Which inventory item helps?"
    hint (hidden := true) "Unfold `reverse`, split with `MyList.length_append`, use `{ih}`, then compute."
    hint (hidden := true) "Try `rw [MyList.reverse, MyList.length_append, {ih}]` and then `rfl`."
    rw [MyList.reverse, MyList.length_append, ih]
    rfl

/-!
# Conclusion

Reusing `MyList.length_append` saved a nested induction. Choosing good lemmas is most of the work in structural induction.

# On paper
Write $[x]$ for $\mathrm{cons}(x, \mathrm{nil})$ and $⧺$ for append. By structural induction on $u$.

*Nil.* $\mathrm{reverse}(\mathrm{nil}) = \mathrm{nil}$, so both lengths are $0$.

*Cons.* Let $u = \mathrm{cons}(x, w)$ and assume $\mathrm{length}(\mathrm{reverse}(w)) = \mathrm{length}(w)$. By the definition of reverse and the length of an append (proved earlier),
$$\mathrm{length}(\mathrm{reverse}(u)) = \mathrm{length}(\mathrm{reverse}(w) ⧺ [x]) = \mathrm{length}(\mathrm{reverse}(w)) + 1 = \mathrm{length}(w) + 1 = \mathrm{length}(u).$$
-/
