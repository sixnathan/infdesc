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
id: gym-number-theory.coprime-sum-product
title: "Sum and product"
difficulty: 3
tags: gcd
needs: division
blocked_theorems: Nat.Coprime.mul_right Nat.coprime_self_add_left Nat.coprime_add_self_left
goal_form: intro h
---
-/

/-- If $\gcd(a, b) = 1$ then $\gcd(a + b, ab) = 1$. -/
theorem gym_nt_coprime_sum_product (a b : ℕ) :
    Nat.Coprime a b → Nat.Coprime (a + b) (a * b) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Let $d = \\gcd(a + b, ab)$. A common divisor of $d$ and $a$ also divides $b$, so $d$ is coprime to $a$. Then $d \\mid ab$ gives $d \\mid b$, and $d \\mid a + b$ gives $d \\mid a$."
  hint (hidden := true) "`Nat.Coprime.dvd_of_dvd_mul_left` cancels the factor $a$, `Nat.dvd_add_right` removes a summand, and `Nat.dvd_gcd` with `Nat.dvd_one` finishes."
  hint (hidden := true) "Try `unfold Nat.Coprime at h ⊢`, then `have hd : Nat.Coprime (Nat.gcd (a + b) (a * b)) a := by ...`."
  unfold Nat.Coprime at h ⊢
  have hd : Nat.Coprime (Nat.gcd (a + b) (a * b)) a := by
    unfold Nat.Coprime
    apply Nat.dvd_one.mp
    rw [← h]
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_right _ _
    · have h1 : Nat.gcd (Nat.gcd (a + b) (a * b)) a ∣ a + b :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp h1
  have hb : Nat.gcd (a + b) (a * b) ∣ b := by
    apply Nat.Coprime.dvd_of_dvd_mul_left hd
    rw [mul_comm]
    exact Nat.gcd_dvd_right _ _
  have ha : Nat.gcd (a + b) (a * b) ∣ a := by
    have h2 : Nat.gcd (a + b) (a * b) ∣ b + a := by
      rw [add_comm]
      exact Nat.gcd_dvd_left _ _
    exact (Nat.dvd_add_right hb).mp h2
  apply Nat.dvd_one.mp
  rw [← h]
  exact Nat.dvd_gcd ha hb

/-!
# On paper
Let $d = \gcd(a + b, ab)$, and let $e$ be a common divisor of $d$ and $a$. Then $e \mid a + b$ and
$e \mid a$, so $e \mid (a + b) - a = b$, and $e \mid \gcd(a, b) = 1$. So $d$ and $a$ are coprime.
Since $d \mid ab = ba$ and $\gcd(d, a) = 1$, $d \mid b$. Then $d \mid (a + b) - b = a$, so $d$
divides $\gcd(a, b) = 1$, and $d = 1$.
-/
