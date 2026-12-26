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
id: gym-book-3.gcd-unique-up-to-sign
title: "Greatest common divisors are unique up to sign"
difficulty: 2
tags: gcd number-theory
needs: division
goal_form: intro h₁ h₂
---
-/

/-- `d` is a greatest common divisor of `a` and `b` (Definition 7.1.11). -/
def IsGcd (a b d : ℤ) : Prop := d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d

/-- Call $d$ *a greatest common divisor* of $a$ and $b$ if $d \mid a$, $d \mid b$, and every common divisor of $a$ and $b$ divides $d$. If $d_1$ and $d_2$ are greatest common divisors of $a, b \in \mathbb{Z}$, then $d_1 = d_2$ or $d_1 = -d_2$. (Book, Exercise 7.1.15) -/
theorem book3_gcd_unique (a b d₁ d₂ : ℤ) :
    IsGcd a b d₁ → IsGcd a b d₂ → d₁ = d₂ ∨ d₁ = -d₂ := by
  hint (hidden := true) "Try `intro h₁ h₂`."
  intro h₁ h₂
  hint (hidden := true) "Facts not met in the story: `mul_left_cancel₀ : a ≠ 0 → a * b = a * c → b = c` and `Int.eq_one_or_neg_one_of_mul_eq_one : z * w = 1 → z = 1 ∨ z = -1`."
  hint (hidden := true) "Each of $d_1, d_2$ is a common divisor, so $d_1 = d_2 k$ and $d_2 = d_1 \\ell$. If $d_1 = 0$, then $d_2 = 0$. Otherwise $d_1 \\ell k = d_1$, so $\\ell k = 1$."
  hint (hidden := true) "Try `obtain ⟨ha₁, hb₁, hc₁⟩ := h₁`, the same for `h₂`, then `obtain ⟨k, hk⟩ := hc₁ d₂ ha₂ hb₂` and `obtain ⟨l, hl⟩ := hc₂ d₁ ha₁ hb₁`."
  obtain ⟨ha₁, hb₁, hc₁⟩ := h₁
  obtain ⟨ha₂, hb₂, hc₂⟩ := h₂
  obtain ⟨k, hk⟩ := hc₁ d₂ ha₂ hb₂
  obtain ⟨l, hl⟩ := hc₂ d₁ ha₁ hb₁
  by_cases h0 : d₁ = 0
  · hint (hidden := true) "Then `d₂ = 0 * l`. Try `left`, `rw [hl, h0]`, `ring`."
    left
    rw [hl, h0]
    ring
  · hint (hidden := true) "Try `have e : d₁ * (l * k) = d₁ * 1 := by rw [← mul_assoc, ← hl, ← hk, mul_one]`."
    have e : d₁ * (l * k) = d₁ * 1 := by rw [← mul_assoc, ← hl, ← hk, mul_one]
    hint (hidden := true) "Try `rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_left_cancel₀ h0 e) with h | h`."
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_left_cancel₀ h0 e) with h | h
    · hint (hidden := true) "Try `left`, `rw [hl, h]`, `ring`."
      left
      rw [hl, h]
      ring
    · hint (hidden := true) "Try `right`, `rw [hl, h]`, `ring`."
      right
      rw [hl, h]
      ring

/-!
# On paper
$d_1$ is a common divisor of $a$ and $b$ and $d_2$ is a greatest common divisor, so $d_1 \mid d_2$;
symmetrically $d_2 \mid d_1$. Write $d_1 = d_2 k$ and $d_2 = d_1 \ell$. If $d_1 = 0$ then $d_2 = 0 = d_1$.
Otherwise $d_1 = d_1 \ell k$, so $\ell k = 1$ and $\ell = \pm 1$; hence $d_2 = \pm d_1$, i.e. $d_1 = d_2$ or $d_1 = -d_2$.
-/
