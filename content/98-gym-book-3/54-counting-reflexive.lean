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
tags: counting
needs: counting
goal_form: intro h
---

# Intro
A relation $R$ on $X$ is reflexive iff the diagonal $\Delta_X = \{(x, x) \mid x \in X\}$ is contained in its graph. So the graphs of reflexive relations are the sets $T$ with $\Delta_X \subseteq T \subseteq X \times X$, and the statement counts such sets for any $D \subseteq S$.
-/

open Finset

/-- Let $D \subseteq S$ be finite sets. There are $2^{|S| - |D|}$ sets $T$ with $D \subseteq T \subseteq S$. Hence, taking $S = X \times X$ and $D = \Delta_X$, if $|X| = n$ there are $2^{n^2 - n}$ reflexive relations on $X$. (Book, Exercise 8.E.5) -/
theorem book3_counting_reflexive {α : Type} [DecidableEq α] (D S : Finset α) :
    D ⊆ S → (S.powerset.filter (fun T => D ⊆ T)).card = 2 ^ (S.card - D.card) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "`Finset.card_nbij' i j hi hj hl hr : s.card = t.card` when `i` maps `s` into `t` (`hi`), `j` maps `t` into `s` (`hj`), and `∀ a ∈ s, j (i a) = a` (`hl`) and `∀ b ∈ t, i (j b) = b` (`hr`)."
  hint (hidden := true) "The sets between $D$ and $S$ match the subsets of $S \\setminus D$: remove $D$, or add it back. First make the right side `(S \\ D).powerset.card` with `Finset.card_sdiff_of_subset` and `Finset.card_powerset`."
  hint (hidden := true) "Try `rw [← Finset.card_sdiff_of_subset h, ← Finset.card_powerset]`."
  rw [← Finset.card_sdiff_of_subset h, ← Finset.card_powerset]
  hint (hidden := true) "Try `apply Finset.card_nbij' (fun T => T \\ D) (fun U => U ∪ D)`."
  apply Finset.card_nbij' (fun T => T \ D) (fun U => U ∪ D)
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hT.1 hx.1, hx.2⟩
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hU ⊢
    constructor
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact (Finset.mem_sdiff.mp (hU hx)).1
      · exact h hx
    · intro x hx
      rw [Finset.mem_union]
      right
      exact hx
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
    ext x
    rw [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact hT.2 hx
    · intro hx
      by_cases hxD : x ∈ D
      · right
        exact hxD
      · left
        exact ⟨hx, hxD⟩
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powerset] at hU
    ext x
    rw [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hx
      rcases hx.1 with h1 | h1
      · exact h1
      · exact absurd h1 hx.2
    · intro hx
      exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hU hx)).2⟩

/-!
# On paper
The map $T \mapsto T \setminus D$ sends a set $T$ with $D \subseteq T \subseteq S$ to a subset of $S \setminus D$, and $U \mapsto U \cup D$ sends a
subset of $S \setminus D$ back to a set between $D$ and $S$. They are inverse to each other: $(T \setminus D) \cup D = T$ as $D \subseteq T$, and
$(U \cup D) \setminus D = U$ as $U$ misses $D$. So there are as many such $T$ as subsets of $S \setminus D$, namely $2^{|S| - |D|}$. For
reflexive relations on $X$ with $|X| = n$, $|X \times X| = n^2$ and $|\Delta_X| = n$, which gives $2^{n^2 - n} = 2^{n(n-1)}$.
-/
