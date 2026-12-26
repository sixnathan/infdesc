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
id: gym-var-2.positive-averages
title: Weighted averages of fractions
difficulty: 2
family: Descent
tags: functional-equations rationals counterexample
needs: functions
---

# Intro

If the values were natural numbers, such a function would have to be constant. Here they are positive rationals.
-/

/-- The following claim is false: if $f : \mathbb{Z} \to \mathbb{Q}$ has $f(x) > 0$ and $3f(x) = f(x - 1) + 2f(x + 1)$ for all $x$, then $f$ is constant. -/
theorem gym_var2_positive_averages :
    ¬ ∀ f : ℤ → ℚ, (∀ x, 0 < f x) → (∀ x, 3 * f x = f (x - 1) + 2 * f (x + 1)) →
      ∀ x y, f x = f y := by
  hint (hidden := true) "Why does the proof for natural-number values break down? What must the values of a counterexample do? For an integer power `r ^ x` with `x : ℤ` and `r ≠ 0`: `zpow_add_one₀ hr x : r ^ (x + 1) = r ^ x * r`, `zpow_sub_one₀ hr x : r ^ (x - 1) = r ^ x * r⁻¹`, and `zpow_pos h x : 0 < r ^ x` from `h : 0 < r`."
  hint (hidden := true) "The values must get smaller and smaller without reaching a least one, and stay positive."
  hint (hidden := true) "Look for f(x) = rˣ. The equation becomes 3r = 1 + 2r²."
  hint (hidden := true) "Try `intro h`, then prove `hpos : ∀ x : ℤ, 0 < (1 / 2 : ℚ) ^ x` and the equation for `(1 / 2) ^ x` with `have`, and look at `h (fun x => (1 / 2 : ℚ) ^ x) hpos heq 0 1`."
  intro h
  have h2 : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have hpos : ∀ x : ℤ, 0 < (1 / 2 : ℚ) ^ x := by
    intro x
    exact zpow_pos (by norm_num) x
  have heq : ∀ x : ℤ, 3 * (1 / 2 : ℚ) ^ x = (1 / 2 : ℚ) ^ (x - 1) + 2 * (1 / 2 : ℚ) ^ (x + 1) := by
    intro x
    rw [zpow_add_one₀ h2, zpow_sub_one₀ h2]
    ring
  have h01 := h (fun x => (1 / 2 : ℚ) ^ x) hpos heq 0 1
  norm_num at h01

/-!
# Conclusion
Every hypothesis of the previous problem holds except one: a set of positive rationals need not have a least element. Being bounded below is not enough; the values must be unable to decrease forever.

# On paper
Let $f(x) = 2^{-x}$ for $x \in \mathbb{Z}$. It is positive, and
$$f(x - 1) + 2f(x + 1) = 2 \cdot 2^{-x} + 2 \cdot \tfrac12 \cdot 2^{-x} = 3 \cdot 2^{-x} = 3f(x),$$
but $f(0) = 1 \neq \tfrac12 = f(1)$, so $f$ is not constant. The claim is false.

How to find it: trying $f(x) = r^x$ turns the equation into $3r = 1 + 2r^2$, i.e. $(2r - 1)(r - 1) = 0$. The root $r = 1$ is the constant solution; $r = \frac12$ is the counterexample.

For $\mathbb{N}$-valued $f$ the claim is true: at a point where $f$ takes its least value $m$, $f(x-1) + 2f(x+1) = 3m$ with both values at least $m$ forces both to equal $m$, and so on outwards.
-/
