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
id: gym-var-5.moving-a-set
title: "Moving a set"
difficulty: 2
tags: sets counterexamples
family: One witness for both
needs: sets numbers
---
# Intro
`sums A B` is the set $A + B$.
-/

/-- All sums of an element of `A` and an element of `B`. -/
def sums (A B : Set ℤ) : Set ℤ := {n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}

/-- For $A, B \subseteq \mathbb{Z}$ let $A + B = \{a + b : a \in A,\ b \in B\}$. (1) $\{a\} + (B \cap C) = (\{a\} + B) \cap (\{a\} + C)$ for all $a$, $B$, $C$. (2) $(A + B) \cap (A + C) \subseteq A + (B \cap C)$ is not true for all $A$, $B$, $C$. -/
theorem var5_moving_a_set :
    (∀ (a : ℤ) (B C : Set ℤ), sums {a} (B ∩ C) = sums {a} B ∩ sums {a} C) ∧
    ¬ ∀ A B C : Set ℤ, sums A B ∩ sums A C ⊆ sums A (B ∩ C) := by
  hint (hidden := true) "An element of $(A + B) \\cap (A + C)$ can be written as a sum in two ways. When do they have to be the same way?"
  hint (hidden := true) "(2) Write $1 = 1 + 0 = 0 + 1$."
  hint (hidden := true) "Try `constructor`. For (2), use $A = \\{0, 1\\}$, $B = \\{0\\}$, $C = \\{1\\}$. Membership in `{0, 1}` is an \"or\": `Or.inl rfl`, `Or.inr rfl`."
  constructor
  · intro a B C
    ext n
    constructor
    · rintro ⟨x, hx, b, ⟨hb, hc⟩, e⟩
      exact ⟨⟨x, hx, b, hb, e⟩, ⟨x, hx, b, hc, e⟩⟩
    · rintro ⟨⟨x, hx, b, hb, e⟩, ⟨y, hy, c, hc, e'⟩⟩
      have hx' : x = a := hx
      have hy' : y = a := hy
      have k : c = b := by omega
      rw [k] at hc
      exact ⟨x, hx, b, ⟨hb, hc⟩, e⟩
  · intro h
    have m : (1 : ℤ) ∈ sums {0, 1} {0} ∩ sums {0, 1} {1} :=
      ⟨⟨1, Or.inr rfl, 0, rfl, by norm_num⟩, ⟨0, Or.inl rfl, 1, rfl, by norm_num⟩⟩
    obtain ⟨_, _, b, ⟨h1, h2⟩, _⟩ := h _ _ _ m
    have h1' : b = 0 := h1
    have h2' : b = 1 := h2
    omega

/-!
# Conclusion
Moving a set by $a$ is the image under $b \mapsto a + b$, which is injective. Addition of *pairs* is not.

# On paper
(1) ($\subseteq$) is clear.

($\supseteq$) Let $n = a + b = a + c$ with $b \in B$, $c \in C$. Then $b = c \in B \cap C$. (2) Let $A = \{0, 1\}$, $B = \{0\}$, $C = \{1\}$. Then $1 = 1 + 0 \in A + B$ and $1 = 0 + 1 \in A + C$, but $B \cap C = \emptyset$, so $A + (B \cap C) = \emptyset$.
-/
