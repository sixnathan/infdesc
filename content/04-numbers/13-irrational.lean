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
id: numbers.irrational
title: Irrational numbers
new_definitions: IsIrrational
new_theorems: Rat.cast_sub
goal_form: intro hx
---

# Intro

**Definition.** A real number $x$ is *irrational* if it is not rational: $x \neq q$ for every
$q \in \mathbb{Q}$. It is a statement about every fraction at once. For example $\sqrt{2}$ is
irrational, but $0.75 = \tfrac{3}{4}$ is not. Here `IsIrrational x` means `∀ q : ℚ, x ≠ q`.

`(q : ℝ)`, shown as `↑q`, is `q` viewed as a real number: a *cast*. `Rat.cast_sub` says
casting respects subtraction:

```
((r - q : ℚ) : ℝ) = (r : ℝ) - (q : ℝ)
```
-/

/-- A real number is irrational if it is not equal to any rational number. -/
def IsIrrational (x : ℝ) : Prop := ∀ q : ℚ, x ≠ q

/-- If $x$ is irrational and $q$ is rational, then $x + q$ is irrational. -/
theorem numbers_irrational (x : ℝ) (q : ℚ) :
    IsIrrational x → IsIrrational (x + q) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint "Start by unfolding the definition, in `hx` and in the goal."
  hint (hidden := true) "Try `unfold IsIrrational at hx ⊢`."
  unfold IsIrrational at hx ⊢
  hint "`≠` is a negation. Introduce a rational `r` with `x + q = r`."
  hint (hidden := true) "Try `intro r hr`."
  intro r hr
  hint "Which rational would `x` equal? Apply `hx` to it."
  hint (hidden := true) "`x + q = r` gives `x = r - q`."
  hint (hidden := true) "Try `apply hx (r - q)`."
  apply hx (r - q)
  hint "The goal casts a difference. Which inventory theorem handles that?"
  hint (hidden := true) "Split the cast. Then `hr` finishes it linearly."
  hint (hidden := true) "Try `rw [Rat.cast_sub]`, then `linarith`."
  rw [Rat.cast_sub]
  linarith

/-!
# Conclusion

Shifting an irrational number by a rational gives another, so irrationals are plentiful once
one exists. Nothing so far shows that one does.

# On paper
Let $x$ be irrational and $q$ rational. To show $x + q$ is irrational, let $r$ be rational and suppose for contradiction that $x + q = r$. Then $x = r - q$. But $r - q$ is rational, since the rationals are closed under subtraction, so $x$ equals a rational number, contradicting the irrationality of $x$. Hence $x + q \ne r$ for every rational $r$, that is, $x + q$ is irrational.
-/
