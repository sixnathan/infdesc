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
id: gym-book-3.rationals-in-interval
title: "Infinitely many rationals in an interval"
difficulty: 3
tags: combinatorics finite-sets reals
---

# Intro
$[a, b] \cap \mathbb{Q}$ is the set of reals in $[a, b]$ that are values of the inclusion $\mathbb{Q} \to \mathbb{R}$.
-/

/-- Always, sometimes or never: for $a < b$ in $\mathbb{R}$, $[a, b] \cap \mathbb{Q}$ is finite. Never: it is infinite. (Book, Exercise 8.E.30) -/
theorem book3_rationals_in_interval (a b : ℝ) (hab : a < b) :
    (Set.Icc a b ∩ Set.range ((↑) : ℚ → ℝ)).Infinite := by
  hint (hidden := true) "Suppose it is finite. The elements greater than $a$ form a finite, nonempty set (there is a rational between $a$ and $b$), so they have a least element $m$. A rational strictly between $a$ and $m$ contradicts minimality."
  hint (hidden := true) "`exists_rat_btwn`, `Set.Finite.subset`, `Set.Finite.mem_toFinset` and `Finset.exists_min_image`."
  hint (hidden := true) "Try `intro hfin`."
  intro hfin
  have hT : (Set.Icc a b ∩ Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioi a).Finite :=
    hfin.subset Set.inter_subset_left
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
  have hne : (hT.toFinset).Nonempty := ⟨q, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨⟨hq1.le, hq2.le⟩, q, rfl⟩, hq1⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hT.toFinset id hne
  rw [Set.Finite.mem_toFinset] at hm
  obtain ⟨⟨⟨hm1, hm2⟩, _⟩, hma⟩ := hm
  rw [Set.mem_Ioi] at hma
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hma
  have hr : (r : ℝ) ∈ hT.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨⟨hr1.le, by linarith⟩, r, rfl⟩, hr1⟩
  have := hmin _ hr
  simp only [id] at this
  linarith

/-!
# On paper
Suppose $S = [a, b] \cap \mathbb{Q}$ is finite. Between any two reals there is a rational, so $S$ contains some $q$ with $a < q < b$;
thus $T = \{x \in S \mid x > a\}$ is finite and nonempty and has a least element $m > a$. Choose a rational $r$ with $a < r < m$.
Then $r \in [a, b]$, so $r \in T$, but $r < m$, contradicting minimality. So $S$ is infinite for all $a < b$.
-/
