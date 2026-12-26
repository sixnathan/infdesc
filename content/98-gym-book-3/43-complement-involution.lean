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
id: gym-book-3.complement-involution
title: "Complement is an involution"
difficulty: 1
tags: sets involutions
disabled_tactics: simp norm_num
needs: set-operations
---

# Intro
Subsets of a set $X$ are `Set X` for a type `X`, and $X \setminus U$ is the complement `Uᶜ`.
-/

/-- The relative complement function $r : \mathcal{P}(X) \to \mathcal{P}(X)$, $r(U) = X \setminus U$, is an involution. (Book, Exercise 8.2.7) -/
theorem book3_complement_involution {X : Type} : Function.Involutive (fun U : Set X => Uᶜ) := by
  hint (hidden := true) "Show $X \\setminus (X \\setminus U) = U$: $x$ is in it iff $x$ is not outside $U$."
  hint (hidden := true) "`compl_compl U : Uᶜᶜ = U`."
  hint (hidden := true) "Try `intro U`."
  intro U
  exact compl_compl U

/-!
# On paper
Let $U \subseteq X$ and $x \in X$. Then $x \in X \setminus (X \setminus U)$ iff $x \notin X \setminus U$ iff $x \in U$. So
$r(r(U)) = U$ for every $U$, i.e. $r \circ r = \mathrm{id}$, and $r$ is an involution.
-/
