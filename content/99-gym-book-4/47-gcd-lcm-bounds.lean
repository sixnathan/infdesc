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
id: gym-book-4.gcd-lcm-bounds
title: "gcd and lcm as inf and sup"
difficulty: 1
tags: orders divisibility
---

# Intro

Spelled out for the divisibility order: an infimum of $\{a, b\}$ divides both and is divisible by every common divisor; a supremum is dual.
-/

/-- For $a, b \in \mathbb{N}$: $\gcd(a, b)$ is a $\mid$-infimum of $\{a, b\}$ and $\operatorname{lcm}(a, b)$ is a $\mid$-supremum. (Book, Exercise 12.1.13) -/
theorem book4_gcd_lcm_bounds (a b : ℕ) :
    (Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ Nat.gcd a b) ∧
    (a ∣ Nat.lcm a b ∧ b ∣ Nat.lcm a b ∧ ∀ c, a ∣ c → b ∣ c → Nat.lcm a b ∣ c) := by
  hint (hidden := true) "Each of the six facts is a basic property of gcd or lcm."
  hint (hidden := true) "`Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, `Nat.dvd_gcd`, `Nat.dvd_lcm_left`, `Nat.dvd_lcm_right`, `Nat.lcm_dvd`."
  hint (hidden := true) "Try `refine ⟨⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, fun c h1 h2 => Nat.dvd_gcd h1 h2⟩, ?_⟩`."
  refine ⟨⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, fun c h1 h2 => Nat.dvd_gcd h1 h2⟩,
    ⟨Nat.dvd_lcm_left a b, Nat.dvd_lcm_right a b, fun c h1 h2 => Nat.lcm_dvd h1 h2⟩⟩

/-!
# On paper
The gcd divides $a$ and $b$, so it is a lower bound of $\{a, b\}$ for $\mid$. Every common divisor $c$ of $a$ and $b$ divides $\gcd(a, b)$ (for instance via Bézout: $\gcd(a, b) = ua + vb$), so it is the greatest lower bound. Dually, $a$ and $b$ divide $\operatorname{lcm}(a, b)$, and every common multiple $c$ is a multiple of the lcm (divide $c$ by the lcm with remainder: the remainder is a smaller common multiple, hence $0$). So the lcm is the least upper bound.
-/
