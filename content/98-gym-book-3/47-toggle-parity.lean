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
id: gym-book-3.toggle-parity
title: "Toggling changes parity"
difficulty: 1
tags: finite-sets involutions parity
needs: finite-sets
---

# Intro
Toggling as in the previous problem: $U \oplus a$ is $U \setminus \{a\}$ if $a \in U$, and $U \cup \{a\}$ otherwise.
-/

/-- Toggle `a` in `U` (Definition 8.2.10). -/
def toggle {X : Type} [DecidableEq X] (U : Finset X) (a : X) : Finset X :=
  if a ∈ U then U.erase a else insert a U

/-- For a finite set $U$ and an element $a$: if $|U|$ is even then $|U \oplus a|$ is odd, and if $|U|$ is odd then $|U \oplus a|$ is even. (Book, Exercise 8.2.13) -/
theorem book3_toggle_parity {X : Type} [DecidableEq X] (U : Finset X) (a : X) :
    (toggle U a).card % 2 ≠ U.card % 2 := by
  hint (hidden := true) "Toggling changes the size by exactly one."
  hint (hidden := true) "After `unfold toggle` and `by_cases h : a ∈ U`, use `simp only [h, ↓reduceIte]`, then `Finset.card_erase_of_mem h` or `Finset.card_insert_of_notMem h`, and `omega`."
  hint (hidden := true) "Try `unfold toggle`."
  unfold toggle
  by_cases h : a ∈ U
  · simp only [h, ↓reduceIte]
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨a, h⟩
    omega
  · simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem h]
    omega

/-!
# On paper
If $a \in U$, then $|U \oplus a| = |U \setminus \{a\}| = |U| - 1$ (and $|U| \geq 1$). If $a \notin U$, then
$|U \oplus a| = |U \cup \{a\}| = |U| + 1$. Either way the size changes by one, which swaps even and odd.
-/
