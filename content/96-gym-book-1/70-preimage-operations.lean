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
id: gym-book-1.preimage-operations
title: "Preimages preserve unions and complements"
difficulty: 1
tags: functions preimages
disabled_tactics: simp norm_num tauto
needs: functions
---
-/

/-- For $f : X \to Y$ and $U, V \subseteq Y$: $f^{-1}[U \cup V] = f^{-1}[U] \cup f^{-1}[V]$ and $f^{-1}[Y \setminus U] = X \setminus f^{-1}[U]$. (Book, Exercise 3.E.21(b)(c)) -/
theorem book1_preimage_operations {X Y : Type} (f : X → Y) (U V : Set Y) :
    f ⁻¹' (U ∪ V) = f ⁻¹' U ∪ f ⁻¹' V ∧ f ⁻¹' (Set.univ \ U) = Set.univ \ f ⁻¹' U := by
  hint (hidden := true) "For each $x$, both sides say the same thing about $f(x)$: '$f(x) \\in U$ or $f(x) \\in V$', and '$f(x) \\notin U$'."
  hint (hidden := true) "Both memberships unfold to the same statement, so after `ext x` the goal is closed by `rfl`."
  hint (hidden := true) "Try `constructor`, then `ext x`."
  constructor
  · ext x
    rfl
  · ext x
    rfl

/-!
# On paper
Let $x \in X$. Then $x \in f^{-1}[U \cup V]$ iff $f(x) \in U \cup V$ iff $f(x) \in U$ or $f(x) \in V$ iff $x \in f^{-1}[U] \cup f^{-1}[V]$. Similarly $x \in f^{-1}[Y \setminus U]$ iff $f(x) \notin U$ iff $x \notin f^{-1}[U]$ iff $x \in X \setminus f^{-1}[U]$. Together with part (a) (intersections), preimages preserve all the basic set operations.
-/
