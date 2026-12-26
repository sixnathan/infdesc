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
id: gym-var-2.two-periods
title: Two repeating patterns
difficulty: 2
family: Combining two numbers
tags: gcd functions integers
needs: division peano
goal_form: intro h35 h48
---
-/

/-- An infinite strip of squares, numbered by $\mathbb{Z}$, is coloured so that squares $35$ apart always have the same colour, and so do squares $48$ apart. Then all the squares have the same colour. -/
theorem gym_var2_two_periods {C : Type*} (f : ℤ → C) :
    (∀ x, f (x + 35) = f x) → (∀ x, f (x + 48) = f x) → ∀ x y, f x = f y := by
  hint (hidden := true) "Try `intro h35 h48`."
  intro h35 h48
  hint (hidden := true) "From square x you may jump 35 or 48 squares, left or right, without changing colour. Where can you get to? Useful: `z.toNat : ℕ` is the integer `z` as a natural number when `z ≥ 0` (and `0` otherwise); `omega` knows this, for instance `x + ((y - x).toNat : ℤ) = y` when `x ≤ y`."
  hint (hidden := true) "If you can get to the next square, you can get everywhere. Solve 35u + 48v = 1 in integers."
  hint (hidden := true) "11 · 35 - 8 · 48 = 1. To use it, first show that f(x + 35n) = f(x) and f(x + 48n) = f(x) for all natural n."
  hint (hidden := true) "Try `have rep : ∀ p : ℤ, (∀ x, f (x + p) = f x) → ∀ (n : ℕ) (x : ℤ), f (x + n * p) = f x`."
  have rep : ∀ p : ℤ, (∀ x, f (x + p) = f x) → ∀ (n : ℕ) (x : ℤ), f (x + n * p) = f x := by
    intro p hp n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x + ((n + 1 : ℕ) : ℤ) * p = x + n * p + p by push_cast; ring, hp, ih]
  have one : ∀ x, f (x + 1) = f x := by
    intro x
    have h1 := rep 48 h48 8 (x + 1)
    have h2 := rep 35 h35 11 x
    rw [show x + 1 + ((8 : ℕ) : ℤ) * 48 = x + ((11 : ℕ) : ℤ) * 35 by push_cast; ring] at h1
    exact h1.symm.trans h2
  have up : ∀ x y, x ≤ y → f x = f y := by
    intro x y hxy
    have := rep 1 one (y - x).toNat x
    rw [show x + ((y - x).toNat : ℤ) * 1 = y by omega] at this
    exact this.symm
  intro x y
  rcases le_total x y with h | h
  · exact up x y h
  · exact (up y x h).symm

/-!
# Conclusion
No equation in sight, but the jumps that preserve colour are closed under adding and subtracting, so they include all combinations $35u + 48v$, and the smallest positive one is $1$.

# On paper
Call $p \in \mathbb{Z}$ a *period* if $f(x + p) = f(x)$ for all $x$. If $p$ is a period then so is $np$ for $n \in \mathbb{N}$, by induction on $n$:
$$f(x + (n + 1)p) = f((x + np) + p) = f(x + np) = f(x).$$
Now $11 \cdot 35 = 385 = 8 \cdot 48 + 1$. So, for every $x$,
$$f(x) = f(x + 11 \cdot 35) = f((x + 1) + 8 \cdot 48) = f(x + 1).$$
Thus $1$ is a period, and therefore every $n \in \mathbb{N}$ is. Given $x \le y$, put $n = y - x$: $f(y) = f(x + n) = f(x)$. So any two squares have the same colour.
-/
