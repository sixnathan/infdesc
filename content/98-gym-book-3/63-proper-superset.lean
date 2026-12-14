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
id: gym-book-3.proper-superset
title: "Every finite set of naturals has a proper superset"
difficulty: 1
tags: combinatorics finite-sets
---

# Intro
Stated for finite sets of natural numbers; the book's argument adds an element not already present.
-/

/-- True or false: every finite set is a proper subset of another finite set. True. (Book, Exercise 8.E.23) -/
theorem book3_proper_superset (s : Finset ℕ) : ∃ t : Finset ℕ, s ⊂ t := by
  hint (hidden := true) "Add an element larger than everything in $s$, such as $\\max s + 1$."
  hint (hidden := true) "`s.sup id` is the maximum (or $0$); `Finset.le_sup` shows `s.sup id + 1 ∉ s`, and `Finset.ssubset_insert` finishes."
  hint (hidden := true) "Try `have hn : s.sup id + 1 ∉ s := by`."
  have hn : s.sup id + 1 ∉ s := by
    intro hm
    have : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) hm
    omega
  exact ⟨insert (s.sup id + 1) s, Finset.ssubset_insert hn⟩

/-!
# On paper
Let $M$ be the largest element of $s$ (or $0$ if $s$ is empty). Then $M + 1 \notin s$, so $t = s \cup \{M + 1\}$ is finite, contains
$s$, and differs from it. Hence $s \subsetneq t$.
-/
