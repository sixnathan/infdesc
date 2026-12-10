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
id: numbers.boss
title: "Boss: towards √2"
---

# Intro

Suppose `a² = 2b²` for integers `a` and `b`. The last level showed that `a` is even. In
this boss level you show that `b` is even too.

The result of the last level is given to you as the hypothesis `key`, for any integers `x`
and `y`.
-/

/-- If $a^2 = 2b^2$, then both $a$ and $b$ are even. -/
theorem numbers_boss (key : ∀ x y : ℤ, x ^ 2 = 2 * y ^ 2 → 2 ∣ x) (a b : ℤ)
    (h : a ^ 2 = 2 * b ^ 2) : 2 ∣ a ∧ 2 ∣ b := by
  hint "`key` works for any `x` and `y`. What does it tell you about `a`?"
  hint (hidden := true) "First record that `a` is even, using `key` and `h`."
  hint (hidden := true) "Try `have ha : 2 ∣ a := key a b h`."
  have ha : 2 ∣ a := key a b h
  constructor
  · exact ha
  · hint "`ha` is a divisibility statement: an `∃` in disguise. Take it apart."
    hint (hidden := true) "Try `obtain ⟨c, hc⟩ := ha`."
    obtain ⟨c, hc⟩ := ha
    hint "To show that `b` is even, can `key` help again? With which `x` and `y`?"
    hint (hidden := true) "Apply `key` to `b` and `c`. It leaves you to prove `b ^ 2 = 2 * c ^ 2`."
    hint (hidden := true) "Try `apply key b c`."
    apply key b c
    hint "Substitute `hc` into `h`; the rest is linear in `b ^ 2` and `c ^ 2`."
    hint (hidden := true) "Try `rw [hc] at h`, then `linarith`."
    rw [hc] at h
    linarith

/-!
# Conclusion

Victory! Here is why this proves that √2 is irrational. If `√2 = a / b` with `b ≠ 0`, then
`a² = 2b²`. You have shown that `a = 2a'` and `b = 2b'`, and then `a'² = 2b'²` with a smaller
non-zero `b'`. Repeating forever would give an endless decreasing sequence of positive
integers, which is impossible.

This style of argument is called *proof by infinite descent* — the method that gives the
book its title. You will make it rigorous in the chapter on induction.
-/
