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
id: inductive-sets.reverse-append
title: Reversing a join
disabled_tactics: simp decide norm_num
---

# Intro

Reversing a join reverses the order of the pieces:
$$\mathrm{rev}(xs \mathbin{+\!\!+} ys) = \mathrm{rev}(ys) \mathbin{+\!\!+} \mathrm{rev}(xs).$$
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

/-- $\mathrm{rev}(xs \mathbin{+\!\!+} ys) = \mathrm{rev}(ys) \mathbin{+\!\!+} \mathrm{rev}(xs)$. -/
theorem inductive_sets_reverse_append {α : Type} (xs ys : MyList α) :
    (xs.append ys).reverse = ys.reverse.append xs.reverse := by
  hint "Which list should you induct on? Where do the functions recurse?"
  hint (hidden := true) "Try `induction xs with`."
  induction xs with
  | nil =>
    hint "Unfold the definitions on `nil`. Which earlier level finishes?"
    hint (hidden := true) "Unfold `append` and `reverse` on `nil`, then use `MyList.append_nil`."
    hint (hidden := true) "Try `rw [MyList.append, MyList.reverse, MyList.append_nil]`."
    rw [MyList.append, MyList.reverse, MyList.append_nil]
  | cons x xs ih =>
    hint "Unfold until `{ih}` applies, then compare the bracketing."
    hint (hidden := true) "Unfold `append`, `reverse` twice, use `{ih}`, then `MyList.append_assoc`."
    hint (hidden := true) "Try `rw [MyList.append, MyList.reverse, MyList.reverse, {ih}, MyList.append_assoc]`."
    rw [MyList.append, MyList.reverse, MyList.reverse, ih, MyList.append_assoc]

/-!
# Conclusion

Now in your inventory as `MyList.reverse_append`.

# On paper
Write $\mathrm{rev}$ for reverse, $⧺$ for append and $[x]$ for $\mathrm{cons}(x, \mathrm{nil})$. We prove $\mathrm{rev}(u ⧺ v) = \mathrm{rev}(v) ⧺ \mathrm{rev}(u)$ by structural induction on $u$.

*Nil.* $\mathrm{rev}(\mathrm{nil} ⧺ v) = \mathrm{rev}(v) = \mathrm{rev}(v) ⧺ \mathrm{nil} = \mathrm{rev}(v) ⧺ \mathrm{rev}(\mathrm{nil})$, using $y ⧺ \mathrm{nil} = y$.

*Cons.* Let $u = \mathrm{cons}(x, w)$ and assume the claim for $w$. Using the definitions, the hypothesis and associativity of $⧺$,
$$\mathrm{rev}(u ⧺ v) = \mathrm{rev}(\mathrm{cons}(x, w ⧺ v)) = \mathrm{rev}(w ⧺ v) ⧺ [x] = (\mathrm{rev}(v) ⧺ \mathrm{rev}(w)) ⧺ [x] = \mathrm{rev}(v) ⧺ (\mathrm{rev}(w) ⧺ [x]) = \mathrm{rev}(v) ⧺ \mathrm{rev}(u).$$
-/
