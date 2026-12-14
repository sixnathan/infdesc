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
difficulty: 1
tags: number-theory gcd
---

# Intro
$d$ is *a greatest common divisor* of $a$ and $b$ if $d \mid a$, $d \mid b$, and every common divisor of $a$ and $b$ divides $d$.
-/

/-- `d` is a greatest common divisor of `a` and `b` (Definition 7.1.11). -/
def IsGcd (a b d : ℤ) : Prop := d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d

/-- If $d_1$ and $d_2$ are greatest common divisors of $a, b \in \mathbb{Z}$, then $d_1 = d_2$ or $d_1 = -d_2$. (Book, Exercise 7.1.15) -/
theorem book3_gcd_unique (a b d₁ d₂ : ℤ) (h₁ : IsGcd a b d₁) (h₂ : IsGcd a b d₂) :
    d₁ = d₂ ∨ d₁ = -d₂ := by
  hint (hidden := true) "Each of $d_1, d_2$ is a common divisor, so each divides the other. Integers that divide each other have the same absolute value."
  hint (hidden := true) "`Int.natAbs_eq_of_dvd_dvd` gives `d₁.natAbs = d₂.natAbs`, and `Int.natAbs_eq_natAbs_iff` turns that into `d₁ = d₂ ∨ d₁ = -d₂`."
  hint (hidden := true) "Try `obtain ⟨ha₁, hb₁, hc₁⟩ := h₁`."
  obtain ⟨ha₁, hb₁, hc₁⟩ := h₁
  obtain ⟨ha₂, hb₂, hc₂⟩ := h₂
  exact Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd (hc₂ d₁ ha₁ hb₁) (hc₁ d₂ ha₂ hb₂))

/-!
# On paper
$d_1$ is a common divisor of $a$ and $b$ and $d_2$ is a greatest common divisor, so $d_1 \mid d_2$;
symmetrically $d_2 \mid d_1$. Write $d_2 = d_1 k$ and $d_1 = d_2 \ell$. If $d_1 = 0$ then $d_2 = 0 = d_1$.
Otherwise $d_1 = d_1 k \ell$, so $k\ell = 1$ and $k = \pm 1$; hence $d_2 = \pm d_1$, i.e. $d_1 = d_2$ or $d_1 = -d_2$.
-/
