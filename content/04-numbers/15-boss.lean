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
title: "Towards √2"
goal_form: intro h
---

# Intro

Suppose $a^2 = 2b^2$ for integers $a$ and $b$. The last level showed that $a$ is even. Here
that result is the hypothesis `key`, for any integers `x` and `y`. Show that $b$ is even too.
-/

/-- If $a^2 = 2b^2$, then both $a$ and $b$ are even. -/
theorem numbers_towards_sqrt_two (key : ∀ x y : ℤ, x ^ 2 = 2 * y ^ 2 → 2 ∣ x) (a b : ℤ) :
    a ^ 2 = 2 * b ^ 2 → 2 ∣ a ∧ 2 ∣ b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`key` works for any `x`, `y`. What does it say about `a`?"
  hint (hidden := true) "Record that `a` is even, using `key` and `h`."
  hint (hidden := true) "Try `have ha : 2 ∣ a := key a b h`."
  have ha : 2 ∣ a := key a b h
  constructor
  · exact ha
  · hint "`ha` is an `∃` in disguise. Take it apart."
    hint (hidden := true) "Try `obtain ⟨c, hc⟩ := ha`."
    obtain ⟨c, hc⟩ := ha
    hint "Can `key` help again? With which `x` and `y`?"
    hint (hidden := true) "`key b c` leaves `b ^ 2 = 2 * c ^ 2` to prove."
    hint (hidden := true) "Try `apply key b c`."
    apply key b c
    hint "Substitute `hc` into `h`. The rest is linear."
    hint (hidden := true) "Try `rw [hc] at h`, then `linarith`."
    rw [hc] at h
    linarith

/-!
# Conclusion

Why √2 is irrational: if $\sqrt 2 = a / b$, then $a$ and $b$ are both even, so halve them and
repeat, forever. Positive integers cannot descend forever. This is *proof by infinite descent*.

# On paper
Suppose $a^2 = 2b^2$. By the given fact (applied to $x = a$, $y = b$), $a$ is even, say $a = 2c$. Substituting, $4c^2 = 2b^2$, so $b^2 = 2c^2$. Applying the given fact again, now to $x = b$ and $y = c$, we find that $b$ is even. Hence both $a$ and $b$ are even.
-/
