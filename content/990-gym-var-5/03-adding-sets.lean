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
id: gym-var-5.adding-sets
title: "Adding sets"
difficulty: 2
tags: sets
family: There is, inside there is
needs: sets numbers
---
# Intro
`sums A B` is the set $A + B$.
-/

/-- All sums of an element of `A` and an element of `B`. -/
def sums (A B : Set ℤ) : Set ℤ := {n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}

/-- For $A, B \subseteq \mathbb{Z}$ let $A + B = \{a + b : a \in A,\ b \in B\}$. Then $(A + B) + C = A + (B + C)$. -/
theorem var5_adding_sets (A B C : Set ℤ) : sums (sums A B) C = sums A (sums B C) := by
  hint (hidden := true) "What does it mean to be in $(A + B) + C$? Write it with every \"there is\" in full."
  hint (hidden := true) "From $n = s + c$ with $s = a + b$ you get three numbers $a$, $b$, $c$. Which element of $B + C$ do you need?"
  hint (hidden := true) "Try `ext n`, `constructor`, `rintro ⟨s, ⟨a, ha, b, hb, h1⟩, c, hc, h2⟩`."
  ext n
  constructor
  · rintro ⟨s, ⟨a, ha, b, hb, h1⟩, c, hc, h2⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, by omega⟩
  · rintro ⟨a, ha, s, ⟨b, hb, c, hc, h1⟩, h2⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, by omega⟩

/-!
# Conclusion
$A + B$ is the image of the pairs $(a, b)$ under addition. Nested sums of sets are images of images.

# On paper
Let $n \in (A+B)+C$. Then $n = s + c$ with $c \in C$ and $s = a + b$, $a \in A$, $b \in B$. So $n = a + (b + c)$ and $b + c \in B + C$, hence $n \in A + (B + C)$. The other inclusion is the same with the brackets moved back.
-/
