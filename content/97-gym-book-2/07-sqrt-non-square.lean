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
id: gym-book-2.sqrt-non-square
title: Square roots of non-squares
difficulty: 3
tags: induction descent irrationality
needs: finite-sets division
goal_form: intro hq h
---

# Intro

These imports have no $\sqrt{\ }$, so "$\sqrt n$ is rational" is written $p^2 = n q^2$ with $q > 0$; the claim is its contrapositive form.
-/

/-- Let $n \in \mathbb{N}$. If $p^2 = n q^2$ for some $p, q \in \mathbb{N}$ with $q > 0$, then $n$ is a perfect square. Equivalently: if $\sqrt n$ is not an integer then it is irrational. (Book, Exercise 4.3.22) -/
theorem gym_book2_sqrt_non_square (n p q : ℕ) :
    0 < q → p ^ 2 = n * q ^ 2 → ∃ m, m ^ 2 = n := by
  hint (hidden := true) "Try `intro hq h`."
  intro hq h
  hint (hidden := true) "Infinite descent on $q$. Write $p = mq + r$ with $0 \\le r < q$ (so $m = \\lfloor \\sqrt n \\rfloor$). If $r = 0$ then $n = m^2$."
  hint (hidden := true) "Otherwise $(nq - mp)^2 = n r^2$ with $0 < r < q$: multiplying $\\sqrt n$ by $\\frac{\\sqrt n - m}{\\sqrt n - m}$. Check it via $(nq - mp)^2 - nr^2 = (n - m^2)(nq^2 - p^2)$, in $\\mathbb{Z}$."
  hint (hidden := true) "Try `induction q using Nat.strong_induction_on generalizing p with | _ q ih => ...`."
  induction q using Nat.strong_induction_on generalizing p with
  | _ q ih =>
    obtain ⟨m, r, hr, hp⟩ : ∃ m r, r < q ∧ p = m * q + r :=
      ⟨p / q, p % q, Nat.mod_lt _ hq, (Nat.div_add_mod' p q).symm⟩
    obtain rfl := hp
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · obtain rfl := h0
      refine ⟨m, ?_⟩
      have hq2 : 0 < q ^ 2 := by positivity
      have h2 : m ^ 2 * q ^ 2 = n * q ^ 2 := by rw [← h]; ring
      exact Nat.eq_of_mul_eq_mul_right hq2 h2
    · have hmp : m * (m * q + r) ≤ n * q := by
        have h1 : m * (m * q + r) * q ≤ n * q * q := by
          calc m * (m * q + r) * q = (m * q + r) * (m * q) := by ring
            _ ≤ (m * q + r) * (m * q + r) := Nat.mul_le_mul_left _ (by omega)
            _ = n * q * q := by rw [← sq, h]; ring
        exact Nat.le_of_mul_le_mul_right h1 hq
      apply ih r hr (n * q - m * (m * q + r)) h0
      have hZ : ((m : ℤ) * q + r) ^ 2 = n * q ^ 2 := by exact_mod_cast h
      have hcast : ((n * q - m * (m * q + r) : ℕ) : ℤ) = (n : ℤ) * q - m * (m * q + r) := by
        rw [Nat.cast_sub hmp]
        push_cast
        ring
      have key : ((n : ℤ) * q - m * (m * q + r)) ^ 2 - n * r ^ 2
          = ((n : ℤ) - m ^ 2) * (n * q ^ 2 - (m * q + r) ^ 2) := by ring
      rw [hZ, sub_self, mul_zero] at key
      have goalZ : ((n * q - m * (m * q + r) : ℕ) : ℤ) ^ 2 = (n : ℤ) * (r : ℤ) ^ 2 := by
        rw [hcast]
        linarith
      exact_mod_cast goalZ

/-!
# On paper
Suppose $p^2 = nq^2$ with $q > 0$; we show $n$ is a square, by strong induction on $q$. Divide: $p = mq + r$ with $0 \le r < q$. If $r = 0$ then $m^2q^2 = nq^2$, so $n = m^2$.

If $0 < r$, put $q' = r$ and $p' = nq - mp$. Since $mq \le p$, $mpq \le p^2 = nq^2$, so $p' \ge 0$. A direct expansion gives
$$p'^2 - nq'^2 = (n - m^2)(nq^2 - p^2) = 0.$$
As $0 < q' < q$, the induction hypothesis for $q'$ shows that $n$ is a square. (Thinking of $\sqrt n = p/q$, this is the descent $\sqrt n = \sqrt n \cdot \frac{\sqrt n - m}{\sqrt n - m} = \frac{n - m\sqrt n}{\sqrt n - m}$.)
-/
