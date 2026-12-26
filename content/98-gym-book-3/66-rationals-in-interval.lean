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
tags: finite-sets reals
needs: counting inequalities
goal_form: intro hab hdense F
---

# Intro
A rational `q : ℚ` is cast to the real `(q : ℝ)`. A set is infinite when it is not contained in any finite set, so the statement says that $[a, b] \cap \mathbb{Q}$ is infinite.
-/

open Finset

/-- Suppose that between any two reals there is a rational. Then for $a < b$ in $\mathbb{R}$ and any finite set $F \subseteq \mathbb{R}$, some rational in $[a, b]$ is not in $F$: $[a, b] \cap \mathbb{Q}$ is infinite. (Book, Exercise 8.E.30) -/
theorem book3_rationals_in_interval (a b : ℝ) :
    a < b → (∀ x y : ℝ, x < y → ∃ q : ℚ, x < q ∧ (q : ℝ) < y) → ∀ (F : Finset ℝ), ∃ q : ℚ, a ≤ q ∧ (q : ℝ) ≤ b ∧ (q : ℝ) ∉ F := by
  hint (hidden := true) "Try `intro hab hdense F`."
  intro hab hdense F
  hint (hidden := true) "Cut $[a, b]$ into $|F| + 1$ intervals of the same length $d$ and take a rational in each. These rationals are all different, so they cannot all lie in $F$."
  hint (hidden := true) "`choose` the rationals `q i` from `hdense`. If all of them were in `F`, the pigeonhole principle on `range (F.card + 1)` would give `q i = q j` with `i ≠ j`."
  hint (hidden := true) "Try `have hba : 0 < b - a := by linarith`."
  have hba : 0 < b - a := by linarith
  obtain ⟨d, hd, hdN⟩ : ∃ d : ℝ, 0 < d ∧ (F.card + 1) * d = b - a :=
    ⟨(b - a) / (F.card + 1), by positivity, by field_simp⟩
  have hI : ∀ i : ℕ, ∃ q : ℚ, a + i * d < q ∧ (q : ℝ) < a + (i + 1) * d := by
    intro i
    apply hdense
    nlinarith
  choose q hq using hI
  by_contra H
  push Not at H
  obtain ⟨i, hi, j, hj, hij, hqij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (F.card + 1)) (t := F) (f := fun i => (q i : ℝ)) (by rw [Finset.card_range]; omega) (by
      intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      have h1 := hq i
      have h2 : (i : ℝ) + 1 ≤ F.card + 1 := by exact_mod_cast hi
      have h3 : ((i : ℝ) + 1) * d ≤ (F.card + 1) * d := by gcongr
      have h4 : (0 : ℝ) ≤ i * d := by positivity
      exact H (q i) (by linarith) (by linarith))
  have key : ∀ i j : ℕ, i < j → (q i : ℝ) < q j := by
    intro i j hlt
    have h1 := hq i
    have h2 := hq j
    have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    have h4 : ((i : ℝ) + 1) * d ≤ j * d := by gcongr
    linarith
  by_cases hlt : i < j
  · have := key i j hlt
    linarith
  · have := key j i (by omega)
    linarith

/-!
# On paper
Let $N = |F|$ and $d = (b - a)/(N + 1) > 0$. For $i = 0, \dots, N$ choose a rational $q_i$ with $a + id < q_i < a + (i+1)d$. Each $q_i$ lies in
$[a, b]$, and if $i < j$ then $q_i < a + (i+1)d \leq a + jd < q_j$, so the $q_i$ are $N + 1$ different rationals. If all were in $F$,
two of them would be equal by the pigeonhole principle, as $|F| = N$. So some $q_i$ is a rational in $[a, b]$ outside $F$. As $F$ was
any finite set, $[a, b] \cap \mathbb{Q}$ is infinite.
-/
