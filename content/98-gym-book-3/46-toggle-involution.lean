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
id: gym-book-3.toggle-involution
title: "Toggling is an involution"
difficulty: 1
tags: involutions finite-sets
needs: finite-sets
---

# Intro
Toggling $a$ in $U$ (Definition 8.2.10): $U \oplus a$ is $U \setminus \{a\}$ if $a \in U$, and $U \cup \{a\}$ otherwise. Subsets are finite sets here.
-/

/-- Toggle `a` in `U` (Definition 8.2.10). -/
def toggle {X : Type} [DecidableEq X] (U : Finset X) (a : X) : Finset X :=
  if a ∈ U then U.erase a else insert a U

/-- For $a \in X$, the function $T_a(U) = U \oplus a$ is an involution. (Book, Exercise 8.2.12) -/
theorem book3_toggle_involution {X : Type} [DecidableEq X] (a : X) :
    Function.Involutive (fun U : Finset X => toggle U a) := by
  hint (hidden := true) "Split on whether $a \\in U$. Removing $a$ and putting it back gives $U$; adding $a$ and removing it gives $U$."
  hint (hidden := true) "`simp [toggle, h, Finset.insert_erase h]` handles the case `h : a ∈ U`; `simp [toggle, h]` the other."
  hint (hidden := true) "Try `intro U`."
  intro U
  by_cases h : a ∈ U
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

/-!
# On paper
If $a \in U$, then $U \oplus a = U \setminus \{a\}$ does not contain $a$, so $(U \oplus a) \oplus a = (U \setminus \{a\}) \cup \{a\} = U$.
If $a \notin U$, then $U \oplus a = U \cup \{a\}$ contains $a$, so $(U \oplus a) \oplus a = (U \cup \{a\}) \setminus \{a\} = U$.
So $T_a \circ T_a = \mathrm{id}$.
-/
