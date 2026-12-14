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
id: gym-book-3.counting-reflexive
title: "Counting reflexive relations"
difficulty: 3
tags: combinatorics relations
---

# Intro
Relations on $X = [n]$ are finite sets of pairs in `Fin n × Fin n`. Reflexive means every diagonal pair $(x, x)$ belongs to the relation.
-/

open Finset

/-- A relation $R$ on $X$ is reflexive iff the diagonal $\Delta_X$ is contained in its graph. Hence, if $|X| = n$, there are $2^{n(n-1)}$ reflexive relations on $X$. (Book, Exercise 8.E.5) -/
theorem book3_counting_reflexive (n : ℕ) :
    (univ.filter (fun R : Finset (Fin n × Fin n) => ∀ x, (x, x) ∈ R)).card = 2 ^ (n * (n - 1)) := by
  hint (hidden := true) "A reflexive relation is the diagonal plus an arbitrary set of off-diagonal pairs. So $R \\mapsto R \\setminus \\Delta$ is a bijection onto the subsets of the $n^2 - n$ off-diagonal pairs."
  hint (hidden := true) "Use `Finset.card_nbij'` with `fun R => R \\ D` and `fun S => S ∪ D`, where `D` is `(univ : Finset (Fin n)).diag` and the target is `univ.offDiag.powerset`; `Finset.offDiag_card` counts the off-diagonal pairs."
  hint (hidden := true) "Try `have hO : (univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by`."
  have hO : (univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rw [← hO, ← Finset.card_powerset]
  apply Finset.card_nbij' (fun R => R \ (univ : Finset (Fin n)).diag)
    (fun S => S ∪ (univ : Finset (Fin n)).diag)
  · intro R _
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_diag] at hp
    rw [Finset.mem_offDiag]
    simp only [Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  · intro S _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro x
    rw [Finset.mem_union, Finset.mem_diag]
    simp
  · intro R hR
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hR
    apply Finset.sdiff_union_of_subset
    intro p hp
    rw [Finset.mem_diag] at hp
    obtain ⟨a, b⟩ := p
    simp only at hp
    rw [← hp.2]
    exact hR a
  · intro S hS
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hS
    apply Finset.union_sdiff_cancel_right
    rw [Finset.disjoint_left]
    intro p hp hpD
    have h1 := hS hp
    rw [Finset.mem_offDiag] at h1
    rw [Finset.mem_diag] at hpD
    exact h1.2.2 hpD.2

/-!
# On paper
$R$ is reflexive iff $(x, x) \in \mathrm{Gr}(R)$ for all $x$, i.e. iff $\Delta_X \subseteq \mathrm{Gr}(R)$. So reflexive relations correspond to sets
$G$ with $\Delta_X \subseteq G \subseteq X \times X$. The map $G \mapsto G \setminus \Delta_X$ is a bijection from these onto the subsets of
$(X \times X) \setminus \Delta_X$, with inverse $S \mapsto S \cup \Delta_X$. That set has $n^2 - n = n(n-1)$ elements, so there are
$2^{n(n-1)}$ reflexive relations.
-/
