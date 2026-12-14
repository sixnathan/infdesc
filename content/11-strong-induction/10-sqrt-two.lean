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
id: strong-induction.sqrt-two
title: "Boss: the square root of two"
---

# Intro

The namesake of the book. If $\sqrt 2 = a/b$ with $b > 0$, then $a^2 = 2b^2$, and no natural
numbers solve that.
-/

/-- There are no natural numbers $a, b$ with $b > 0$ and $a^2 = 2b^2$, so $\sqrt2$ is irrational. -/
theorem strong_sqrt_two : ¬ ∃ a b : ℕ, 0 < b ∧ a ^ 2 = 2 * b ^ 2 := by
  hint "Which result of this world shows that nothing has a property?"
  hint (hidden := true) "Infinite descent on `P b := 0 < b ∧ ∃ a, a ^ 2 = 2 * b ^ 2`."
  hint (hidden := true) "Try `have step : ∀ b, (0 < b ∧ ∃ a, a ^ 2 = 2 * b ^ 2) → ∃ c < b, (0 < c ∧ ∃ a, a ^ 2 = 2 * c ^ 2) := by`."
  have step : ∀ b, (0 < b ∧ ∃ a, a ^ 2 = 2 * b ^ 2) →
      ∃ c < b, (0 < c ∧ ∃ a, a ^ 2 = 2 * c ^ 2) := by
    hint "Unpack the hypothesis."
    hint (hidden := true) "Try `rintro b ⟨hb, a, hab⟩`."
    rintro b ⟨hb, a, hab⟩
    hint "What does `hab` tell you about `a ^ 2`?"
    hint (hidden := true) "`a ^ 2` is even, with witness `b ^ 2`."
    hint (hidden := true) "Try `have hsq : Even (a ^ 2) := by`."
    have hsq : Even (a ^ 2) := by
      hint "`Even (a ^ 2)` means `∃ r, a ^ 2 = r + r`."
      hint (hidden := true) "Try `use b ^ 2`, then `rw [hab]` and `ring`."
      use b ^ 2
      rw [hab]
      ring
    hint "So what about `a`?"
    hint (hidden := true) "`a` is even by `even_of_even_sq`. Substitute `a = c + c`."
    hint (hidden := true) "Try `obtain ⟨c, rfl⟩ := even_of_even_sq a hsq`."
    obtain ⟨c, rfl⟩ := even_of_even_sq a hsq
    hint "What does `hab` now say about `b ^ 2`?"
    hint (hidden := true) "`b ^ 2 = 2 * c ^ 2`, by `linarith` from `hab`."
    hint (hidden := true) "Try `have hbc : b ^ 2 = 2 * c ^ 2 := by linarith`."
    have hbc : b ^ 2 = 2 * c ^ 2 := by linarith
    hint "Which number gives the smaller solution?"
    hint (hidden := true) "Try `use c`."
    use c
    constructor
    · hint "Why is `c < b`?"
      hint (hidden := true) "Non-linear reasoning, from `hbc` and `0 < b`."
      hint (hidden := true) "Try `nlinarith`."
      nlinarith
    · constructor
      · hint "Why is `0 < c`?"
        hint (hidden := true) "Non-linear reasoning again, from `hbc` and `hb`."
        hint (hidden := true) "Try `nlinarith`."
        nlinarith
      · hint "Which `a` goes with `c`?"
        hint (hidden := true) "The partner of `c` is `b`, by `hbc`."
        hint (hidden := true) "Try `use b`."
        use b
  hint "Take apart a supposed solution."
  hint (hidden := true) "Try `rintro ⟨a, b, hb, hab⟩`."
  rintro ⟨a, b, hb, hab⟩
  hint "Now use `step`."
  hint (hidden := true) "`infinite_descent _ step b` says `b` is not part of a solution."
  hint (hidden := true) "Try `exact infinite_descent _ step b ⟨hb, a, hab⟩`."
  exact infinite_descent _ step b ⟨hb, a, hab⟩

/-!
# Conclusion

Descent is why every fraction has lowest terms: dividing out common factors must stop. Here it halved every solution until none was left.

# On paper
We use infinite descent on $b$, with the property "$b > 0$ and $a^2 = 2b^2$ for some $a$". Suppose $b$ has it. Then $a^2$ is even, so $a$ is even by the previous level: $a = 2c$. From $4c^2 = 2b^2$ we get $b^2 = 2c^2$. If $c = 0$ then $b = 0$, so $c > 0$; and $b^2 = 2c^2 > c^2$ gives $c < b$. So $c$ is a smaller number with the property (witnessed by $b$). By infinite descent, no $b$ has it, so there are no $a, b$ with $b > 0$ and $a^2 = 2b^2$.
-/
