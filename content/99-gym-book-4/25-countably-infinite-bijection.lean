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
id: gym-book-4.countably-infinite-bijection
title: "Countably infinite sets are in bijection"
difficulty: 1
tags: cardinality countability
---
-/

open Cardinal

/-- If $X$ and $Y$ are both countably infinite, there is a bijection $X \to Y$. (Book, Exercise 10.E.36) -/
theorem book4_countably_infinite_bijection (α β : Type) [Countable α] [Infinite α] [Countable β]
    [Infinite β] : Nonempty (α ≃ β) := by
  hint (hidden := true) "Both have cardinality $\\aleph_0$, and equal cardinalities mean a bijection exists."
  hint (hidden := true) "`Cardinal.eq : #α = #β ↔ Nonempty (α ≃ β)` and `mk_eq_aleph0`."
  hint (hidden := true) "Try `rw [← Cardinal.eq, mk_eq_aleph0, mk_eq_aleph0]`."
  rw [← Cardinal.eq, mk_eq_aleph0, mk_eq_aleph0]

/-!
# On paper
A countably infinite set $X$ admits a bijection $f : \mathbb{N} \to X$, and likewise there is a bijection $g : \mathbb{N} \to Y$. Then $g \circ f^{-1} : X \to Y$ is a composite of bijections, hence a bijection. (In cardinal terms: $|X| = \aleph_0 = |Y|$.)
-/
