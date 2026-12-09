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

Time for the namesake of the book. If $\sqrt 2 = a/b$ for natural numbers $a, b$ with
$b > 0$, then $a^2 = 2b^2$. We show this is impossible **by infinite descent**.

Suppose $a^2 = 2b^2$ with $b > 0$. Then $a^2$ is even, so $a$ is even, $a = c + c$. Then
$4c^2 = 2b^2$, so $b^2 = 2c^2$: the pair $(b, c)$ is another solution, and $0 < c < b$.
So every solution has a smaller one, and by `infinite_descent` there are none.

Use the property `P b := 0 < b ∧ ∃ a, a ^ 2 = 2 * b ^ 2`. Your inventory has
`infinite_descent` and `even_of_even_sq`.
-/

/-- There are no natural numbers $a, b$ with $b > 0$ and $a^2 = 2b^2$; that is, $\sqrt2$ is
irrational. -/
theorem strong_sqrt_two : ¬ ∃ a b : ℕ, 0 < b ∧ a ^ 2 = 2 * b ^ 2 := by
  hint "Prove the descent step first:
    `have step : ∀ b, (0 < b ∧ ∃ a, a ^ 2 = 2 * b ^ 2) → ∃ c < b, (0 < c ∧ ∃ a, a ^ 2 = 2 * c ^ 2) := by`"
  have step : ∀ b, (0 < b ∧ ∃ a, a ^ 2 = 2 * b ^ 2) →
      ∃ c < b, (0 < c ∧ ∃ a, a ^ 2 = 2 * c ^ 2) := by
    hint "Unpack: `rintro b ⟨hb, a, hab⟩`."
    rintro b ⟨hb, a, hab⟩
    hint "Show that `a ^ 2` is even: `have hsq : Even (a ^ 2) := by` and give `b ^ 2` as the
      witness."
    have hsq : Even (a ^ 2) := by
      hint (hidden := true) "`use b ^ 2`, `rw [hab]`, `ring`."
      use b ^ 2
      rw [hab]
      ring
    hint "So `a` is even: `obtain ⟨c, rfl⟩ := even_of_even_sq a hsq`."
    obtain ⟨c, rfl⟩ := even_of_even_sq a hsq
    hint "Now `hab : (c + c) ^ 2 = 2 * b ^ 2`. Derive `b ^ 2 = 2 * c ^ 2` with `linarith`."
    have hbc : b ^ 2 = 2 * c ^ 2 := by linarith
    hint "The smaller solution is `c`."
    use c
    constructor
    · hint "`c < b` follows from `b ^ 2 = 2 * c ^ 2` and `0 < b`, by non-linear reasoning."
      hint (hidden := true) "`nlinarith`"
      nlinarith
    · constructor
      · hint (hidden := true) "`nlinarith`"
        nlinarith
      · hint "The partner of `c` is `b`."
        hint (hidden := true) "`use b`"
        use b
  hint "Now take apart a supposed solution and let `infinite_descent` do the rest."
  rintro ⟨a, b, hb, hab⟩
  hint (hidden := true) "`exact infinite_descent _ step b ⟨hb, a, hab⟩`"
  exact infinite_descent _ step b ⟨hb, a, hab⟩

/-!
# Conclusion

Every rational number is $a/b$ in lowest terms, and descent is the reason: dividing by common
factors must stop. Here descent did the dividing for us: from any solution, it kept halving
until nothing was left.

That completes Chapter 4. Induction will keep coming back, in number theory, counting,
and inductively defined sets.
-/
