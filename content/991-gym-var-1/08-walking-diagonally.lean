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
id: gym-var-1.walking-diagonally
title: "Walking diagonally"
difficulty: 2
tags: functions functional-equations integers
family: Factoring through a map
needs: functions strong-induction
goal_form: intro hf
---
-/

/-- Let $f : \mathbb{Z} \times \mathbb{Z} \to X$ satisfy $f(a+1, b+1) = f(a,b)$ for all $a, b \in \mathbb{Z}$. Then there is exactly one function $h : \mathbb{Z} \to X$ with $f(a,b) = h(a-b)$ for all $a, b \in \mathbb{Z}$. -/
theorem gym_var1_walking_diagonally {X : Type} (f : ℤ → ℤ → X) :
    (∀ a b, f (a + 1) (b + 1) = f a b) → ∃! h : ℤ → X, ∀ a b, f a b = h (a - b) := by
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint (hidden := true) "If $h$ exists, what must $h(d)$ be? Put a convenient $b$ into the equation."
  hint (hidden := true) "$h(d) = f(d, 0)$. To prove that it works you need $f(a,b) = f(a-b, 0)$: many diagonal steps, up or down."
  hint (hidden := true) "Show $f(d + b, b) = f(d, 0)$ for all $d$ and all integers $b$ by induction on $b$, in both directions (`Int.induction_on`)."
  hint (hidden := true) "Try `have walk : ∀ d b : ℤ, f (d + b) b = f d 0 := by ...`."
  have walk : ∀ d b : ℤ, f (d + b) b = f d 0 := by
    intro d b
    induction b using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hf (d + n) n, add_assoc]
    | pred n ih =>
      rw [← ih, ← hf (d + (-n - 1)) (-n - 1)]
      have h1 : d + (-(n : ℤ) - 1) + 1 = d + -n := by ring
      have h2 : -(n : ℤ) - 1 + 1 = -n := by ring
      rw [h1, h2]
  use fun d => f d 0
  constructor
  · intro a b
    have h := walk (a - b) b
    rw [sub_add_cancel] at h
    exact h
  · intro h hh
    funext d
    rw [hh d 0, sub_zero]

/-!
# Conclusion
$x^2$ became $a - b$: again $f$ depends only on part of the information in its input. What changed: the hypothesis is only about neighbours, so induction had to turn it into "same difference, same value" before $h$ could be defined.

# On paper
*Claim:* $f(d+b, b) = f(d, 0)$ for all $d, b \in \mathbb{Z}$. For $b = 0$ this is clear. If it holds for some $b$, then the hypothesis gives $f(d+b+1, b+1) = f(d+b, b) = f(d,0)$, so it holds for $b+1$. It also gives $f(d+b, b) = f(d+b-1, b-1)$, so $f(d + (b-1), b-1) = f(d,0)$ and it holds for $b-1$. By induction upwards and downwards from $0$, it holds for all integers $b$.

*Existence.* Let $h(d) = f(d,0)$. The claim with $d = a - b$ says $f(a,b) = f(a-b,0) = h(a-b)$.

*Uniqueness.* If $h$ is any function with $f(a,b) = h(a-b)$ for all $a,b$, then $b = 0$ gives $h(a) = f(a,0)$ for all $a$. So $h$ is determined by $f$.
-/
