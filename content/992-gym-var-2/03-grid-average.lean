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
id: gym-var-2.grid-average
title: Numbers on a grid
difficulty: 3
family: Descent
tags: well-ordering descent integers
needs: strong-induction
goal_form: intro h
---
-/

/-- A natural number $f(x, y)$ is written at every point $(x, y) \in \mathbb{Z}^2$, and each number is the average of its four neighbours. Then all the numbers are equal. -/
theorem gym_var2_grid_average (f : ℤ → ℤ → ℕ) :
    (∀ x y, 4 * f x y = f (x + 1) y + f (x - 1) y + f x (y + 1) + f x (y - 1)) → ∀ x y u v, f x y = f u v := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "The grid is infinite, but the numbers written on it are natural numbers. Which point would you look at first? Useful: `z.toNat : ℕ` is the integer `z` as a natural number when `z ≥ 0` (and `0` otherwise); `omega` knows this, for instance `a + ((x - a).toNat : ℤ) = x` when `a ≤ x`."
  hint (hidden := true) "Some point carries the smallest number m. What can its neighbours carry, if none is below m and their average is m?"
  hint (hidden := true) "The neighbours of an m are all m. Walk from the minimal point to any other point, one step at a time (induction on the number of steps, in each direction)."
  hint (hidden := true) "Try `have hmin : ∃ a b, ∀ x y, f a b ≤ f x y`. To get it, prove by strong induction on n that if n = f a b for some a, b then a minimum exists."
  have hmin : ∃ a b, ∀ x y, f a b ≤ f x y := by
    have aux : ∀ n a b, f a b = n → ∃ a b, ∀ x y, f a b ≤ f x y := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b hab
        by_cases hlow : ∃ x y, f x y < f a b
        · obtain ⟨x, y, hxy⟩ := hlow
          exact ih (f x y) (by omega) x y rfl
        · push Not at hlow
          exact ⟨a, b, hlow⟩
    exact aux _ 0 0 rfl
  obtain ⟨a, b, hab⟩ := hmin
  have walk : ∀ n : ℕ, ∀ x y, f x y = f a b →
      f (x + n) y = f a b ∧ f (x - n) y = f a b ∧ f x (y + n) = f a b ∧ f x (y - n) = f a b := by
    have step : ∀ x y, f x y = f a b →
        f (x + 1) y = f a b ∧ f (x - 1) y = f a b ∧ f x (y + 1) = f a b ∧ f x (y - 1) = f a b := by
      intro x y hxy
      have := h x y
      have h1 := hab (x + 1) y
      have h2 := hab (x - 1) y
      have h3 := hab x (y + 1)
      have h4 := hab x (y - 1)
      omega
    intro n
    induction n with
    | zero => intro x y hxy; simp [hxy]
    | succ n ih =>
      intro x y hxy
      obtain ⟨h1, h2, h3, h4⟩ := ih x y hxy
      have e1 : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by push_cast; ring
      have e2 : x - ((n + 1 : ℕ) : ℤ) = x - n - 1 := by push_cast; ring
      have e3 : y + ((n + 1 : ℕ) : ℤ) = y + n + 1 := by push_cast; ring
      have e4 : y - ((n + 1 : ℕ) : ℤ) = y - n - 1 := by push_cast; ring
      rw [e1, e2, e3, e4]
      exact ⟨(step _ _ h1).1, (step _ _ h2).2.1, (step _ _ h3).2.2.1, (step _ _ h4).2.2.2⟩
  have all : ∀ x y, f x y = f a b := by
    intro x y
    have hx : f x b = f a b := by
      rcases le_total a x with hx | hx
      · have := (walk (x - a).toNat a b rfl).1
        rw [show a + ((x - a).toNat : ℤ) = x by omega] at this
        exact this
      · have := (walk (a - x).toNat a b rfl).2.1
        rw [show a - ((a - x).toNat : ℤ) = x by omega] at this
        exact this
    rcases le_total b y with hy | hy
    · have := (walk (y - b).toNat x b hx).2.2.1
      rw [show b + ((y - b).toNat : ℤ) = y by omega] at this
      exact this
    · have := (walk (b - y).toNat x b hx).2.2.2
      rw [show b - ((b - y).toNat : ℤ) = y by omega] at this
      exact this
  intro x y u v
  rw [all x y, all u v]

/-!
# Conclusion
The thing that cannot shrink forever is now a *value* of a function, not an unknown in an equation. Instead of descending step by step we jumped straight to the least value and asked what surrounds it.

# On paper
The set of values of $f$ is a nonempty set of natural numbers, so it has a least element $m = f(a, b)$.

*If $f(x, y) = m$, then all four neighbours of $(x, y)$ have value $m$.* Each neighbour has value at least $m$, and the four values add up to $4m$. If one were larger than $m$, the sum would exceed $4m$. So all equal $m$.

By induction on $n$, every point reached from $(a, b)$ by $n$ unit steps has value $m$. Any point $(x, y)$ is reached by $|x - a|$ horizontal steps followed by $|y - b|$ vertical steps. So $f(x, y) = m$ for every $(x, y)$, and any two values are equal.
-/
