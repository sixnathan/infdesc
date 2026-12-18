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
id: gym-var-5.room-in-the-middle
title: "Room in the middle"
difficulty: 2
tags: relations composition quantifiers
family: There is, inside there is
---
-/

/-- (1) For $a, b \in \mathbb{N}$ there is $c \in \mathbb{N}$ with $a < c$ and $c < b$ if and only if $a + 2 \le b$. (2) For $a, b \in \mathbb{Q}$ there is $c \in \mathbb{Q}$ with $a < c$ and $c < b$ if and only if $a < b$. -/
theorem var5_room_in_the_middle :
    (∀ a b : ℕ, (∃ c, a < c ∧ c < b) ↔ a + 2 ≤ b) ∧ ∀ a b : ℚ, (∃ c, a < c ∧ c < b) ↔ a < b := by
  hint (hidden := true) "In one direction you are given $c$. In the other you have to name one, in terms of $a$ and $b$."
  hint (hidden := true) "$c = a + 1$ for (1), and the midpoint for (2)."
  hint (hidden := true) "Try `constructor`, `intro a b`, `constructor`, `rintro ⟨c, h1, h2⟩`."
  constructor
  · intro a b
    constructor
    · rintro ⟨c, h1, h2⟩
      omega
    · intro h
      exact ⟨a + 1, by omega, by omega⟩
  · intro a b
    constructor
    · rintro ⟨c, h1, h2⟩
      linarith
    · intro h
      exact ⟨(a + b) / 2, by linarith, by linarith⟩

/-!
# Conclusion
Following $<$ by $<$ gives $<$ again on $\mathbb{Q}$, but on $\mathbb{N}$ it gives "at least two larger". The same composite, taken in two worlds.

# On paper
(1) If $a < c < b$, then $a + 1 \le c$ and $c + 1 \le b$, so $a + 2 \le b$. If $a + 2 \le b$, take $c = a + 1$. (2) If $a < c < b$, then $a < b$. If $a < b$, take $c = \frac{a + b}{2}$.
-/
