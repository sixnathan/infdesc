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
id: gym-var-5.mirror-images
title: "Plus and minus"
difficulty: 3
tags: preimages sets
family: Only what the map can see
needs: functions
---
-/

/-- Let $A \subseteq \mathbb{Z}$. Then $-x \in A$ for every $x \in A$ if and only if there is $B \subseteq \mathbb{Z}$ such that for all $x$: $x \in A$ if and only if $x^2 \in B$. -/
theorem var5_mirror_images (A : Set ℤ) :
    (∀ x ∈ A, -x ∈ A) ↔ ∃ B : Set ℤ, ∀ x, x ∈ A ↔ x * x ∈ B := by
  hint (hidden := true) "Which set $B$ can you build from $A$? What has to be checked about it? A library fact may help: `mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`."
  hint (hidden := true) "Let $B$ be the set of squares of elements of $A$. If $x^2 = a^2$ with $a \\in A$, how are $x$ and $a$ related?"
  hint (hidden := true) "From $a^2 = x^2$ get $(a - x)(a + x) = 0$ with `ring`, and then use `mul_eq_zero.mp`."
  hint (hidden := true) "Try `constructor`, `intro h`, `use {y | ∃ a ∈ A, a * a = y}`."
  constructor
  · intro h
    use {y | ∃ a ∈ A, a * a = y}
    intro x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨a, ha, e⟩
      have f : (a - x) * (a + x) = 0 := by
        have f1 : (a - x) * (a + x) = a * a - x * x := by ring
        rw [f1, e]
        ring
      rcases mul_eq_zero.mp f with f | f
      · have k : x = a := by omega
        rw [k]
        exact ha
      · have k : x = -a := by omega
        rw [k]
        exact h a ha
  · rintro ⟨B, hB⟩ x hx
    rw [hB] at hx ⊢
    rw [show -x * -x = x * x by ring]
    exact hx

/-!
# Conclusion
Squaring cannot see the sign. So the sets that can be described through squares are the ones that don't care about the sign.

# On paper
($\Rightarrow$) Let $B = \{a^2 : a \in A\}$. If $x \in A$, then $x^2 \in B$. If $x^2 \in B$, then $x^2 = a^2$ with $a \in A$, so $(a - x)(a + x) = 0$ and $x = a$ or $x = -a$. Both are in $A$.

($\Leftarrow$) Let $x \in A$. Then $(-x)^2 = x^2 \in B$, so $-x \in A$.
-/
