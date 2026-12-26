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
id: gym-book-1.preimage-odd
title: "A preimage in the integers"
difficulty: 1
tags: functions preimages parity
needs: functions
---
-/

/-- For $f : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}$, $f(a, b) = a + 2b$, the preimage of the odd integers is $\{(a, b) \mid a \text{ is odd}\}$. (Book, Exercise 3.E.17) -/
theorem book1_preimage_odd : (fun p : ℤ × ℤ ↦ p.1 + 2 * p.2) ⁻¹' {n | Odd n} = {p | Odd p.1} := by
  hint (hidden := true) "$a + 2b$ and $a$ differ by an even number, so they have the same parity."
  hint (hidden := true) "If $a + 2b = 2k + 1$, then $a = 2(k - b) + 1$; conversely $a = 2k + 1$ gives $a + 2b = 2(k + b) + 1$."
  hint (hidden := true) "Try `ext ⟨a, b⟩`, then `constructor`."
  ext ⟨a, b⟩
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - b, by simp only at hk; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + b, by simp only at hk ⊢; linarith⟩

/-!
# On paper
Let $(a, b) \in \mathbb{Z} \times \mathbb{Z}$. If $a + 2b = 2k + 1$, then $a = 2(k - b) + 1$ is odd. Conversely, if $a = 2k + 1$, then $a + 2b = 2(k + b) + 1$ is odd. So $f(a, b)$ is odd exactly when $a$ is odd, which is what the set equality says.
-/
