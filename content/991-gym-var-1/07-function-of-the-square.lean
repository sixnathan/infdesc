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
id: gym-var-1.function-of-the-square
title: "Even functions"
difficulty: 3
tags: functions integers choice
family: Factoring through a map
needs: injections
---
-/

/-- Let $f : \mathbb{Z} \to X$ be a function to some set $X$. Then $f(-x) = f(x)$ for all $x \in \mathbb{Z}$ if and only if there is a function $h : \mathbb{Z} \to X$ with $f(x) = h(x^2)$ for all $x \in \mathbb{Z}$. -/
theorem gym_var1_function_of_square {X : Type} (f : ℤ → X) :
    (∀ x, f (-x) = f x) ↔ ∃ h : ℤ → X, ∀ x, f x = h (x ^ 2) := by
  hint (hidden := true) "For ($\\Rightarrow$): $h(y)$ must be defined for every integer $y$, also when $y$ is not a square. When $y$ is a square, what could go wrong? Useful: `sq_eq_sq_iff_eq_or_eq_neg : a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b`."
  hint (hidden := true) "If $y = a^2$, put $h(y) = f(a)$; another root of $y$ is $\\pm a$, so it gives the same value. If $y$ is not a square, $h(y)$ can be anything, such as $f(0)$."
  hint (hidden := true) "First prove that each $y$ has a suitable value: `have hval : ∀ y : ℤ, ∃ v, ∀ x, x ^ 2 = y → f x = v`. Then `choose`."
  constructor
  · intro hf
    have hval : ∀ y : ℤ, ∃ v, ∀ x, x ^ 2 = y → f x = v := by
      intro y
      by_cases hy : ∃ a : ℤ, a ^ 2 = y
      · obtain ⟨a, ha⟩ := hy
        use f a
        intro x hx
        have hsq : x ^ 2 = a ^ 2 := by rw [hx, ha]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · rw [h]
        · rw [h, hf]
      · use f 0
        intro x hx
        exfalso
        apply hy
        use x
    choose h hh using hval
    use h
    intro x
    exact hh (x ^ 2) x rfl
  · rintro ⟨h, hh⟩ x
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    rw [hh, hh x, hsq]

/-!
# Conclusion
"Being a function of $x^2$" means: whenever two inputs have the same square, $f$ gives the same value. Two things made it work: the value chosen at a square does not depend on the root, and elsewhere any value will do.

# On paper
($\Leftarrow$) If $f(x) = h(x^2)$ for all $x$, then $f(-x) = h((-x)^2) = h(x^2) = f(x)$.

($\Rightarrow$) Suppose $f(-x) = f(x)$ for all $x$. Define $h : \mathbb{Z} \to X$ as follows. If $y$ is a square, choose some $a$ with $a^2 = y$ and let $h(y) = f(a)$. If $y$ is not a square, let $h(y) = f(0)$.

Let $x \in \mathbb{Z}$ and let $a$ be the root chosen for $y = x^2$. Then $x^2 = a^2$, so $(x-a)(x+a) = 0$, and $x = a$ or $x = -a$. In the first case $f(x) = f(a)$, in the second $f(x) = f(-a) = f(a)$ by hypothesis. So $f(x) = f(a) = h(x^2)$.
-/
