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
id: gym-book-4.six-fractions
title: "Three fractions sum to at least six"
difficulty: 3
tags: inequalities
needs: inequalities
goal_form: intro ha hb hc
---
-/

/-- For $a, b, c > 0$: $\dfrac{b+c}{a} + \dfrac{c+a}{b} + \dfrac{a+b}{c} \ge 6$, with equality if and only if $a = b = c$. (Book, Exercise 9.E.8) -/
theorem book4_six_fractions (a b c : ℝ) :
    0 < a → 0 < b → 0 < c → (b + c) / a + (c + a) / b + (a + b) / c ≥ 6 ∧
    ((b + c) / a + (c + a) / b + (a + b) / c = 6 ↔ a = b ∧ b = c) := by
  hint (hidden := true) "Try `intro ha hb hc`."
  intro ha hb hc
  hint (hidden := true) "Group the six terms in pairs $\\frac ba + \\frac ab$; each pair minus $2$ is $\\frac{(a-b)^2}{ab} \\ge 0$. So the sum minus $6$ is a sum of three non-negative terms."
  hint (hidden := true) "Prove the identity with `field_simp` then `ring`; each term is non-negative by `positivity`. For equality, each term is $0$, and `div_eq_zero_iff` leaves $(a-b)^2 = 0$."
  hint (hidden := true) "Try `have key : (b + c) / a + (c + a) / b + (a + b) / c - 6 = (a - b) ^ 2 / (a * b) + (b - c) ^ 2 / (b * c) + (c - a) ^ 2 / (c * a)`."
  have key : (b + c) / a + (c + a) / b + (a + b) / c - 6
      = (a - b) ^ 2 / (a * b) + (b - c) ^ 2 / (b * c) + (c - a) ^ 2 / (c * a) := by
    field_simp
    ring
  have h1 : 0 ≤ (a - b) ^ 2 / (a * b) := by positivity
  have h2 : 0 ≤ (b - c) ^ 2 / (b * c) := by positivity
  have h3 : 0 ≤ (c - a) ^ 2 / (c * a) := by positivity
  constructor
  · linarith
  constructor
  · intro h
    have e1 : (a - b) ^ 2 / (a * b) = 0 := by linarith
    have e2 : (b - c) ^ 2 / (b * c) = 0 := by linarith
    rw [div_eq_zero_iff] at e1 e2
    rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · constructor
        · nlinarith [sq_nonneg (a - b)]
        · nlinarith [sq_nonneg (b - c)]
      · nlinarith [mul_pos hb hc]
    · nlinarith [mul_pos ha hb]
  · rintro ⟨rfl, rfl⟩
    field_simp
    ring

/-!
# On paper
Regroup the sum as $\left(\frac ba + \frac ab\right) + \left(\frac cb + \frac bc\right) + \left(\frac ac + \frac ca\right)$. Since $\frac ba + \frac ab - 2 = \frac{(a-b)^2}{ab}$, we get
$$S - 6 = \frac{(a-b)^2}{ab} + \frac{(b-c)^2}{bc} + \frac{(c-a)^2}{ca},$$
where $S$ is the given sum. Each term is $\ge 0$ because $a, b, c > 0$, so $S \ge 6$. If $S = 6$, the three terms sum to $0$, so each is $0$; hence $(a - b)^2 = 0$ and $(b - c)^2 = 0$, i.e. $a = b = c$. Conversely, if $a = b = c$ then each fraction is $2$ and $S = 6$.
-/
