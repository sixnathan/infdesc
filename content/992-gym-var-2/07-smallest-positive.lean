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
id: gym-var-2.smallest-positive
title: The smallest positive value
difficulty: 2
family: Combining two numbers
tags: gcd division number-theory integers
needs: division
goal_form: intro hd hform hmin
---
-/

/-- Let $a, b \in \mathbb{Z}$, and let $d$ be the smallest positive number of the form $ax + by$ with $x, y \in \mathbb{Z}$. Then $d$ divides $a$ and $b$, and every common divisor of $a$ and $b$ divides $d$. -/
theorem gym_var2_smallest_positive (a b d : ℤ) :
    0 < d → (∃ x y, a * x + b * y = d) → (∀ x y, 0 < a * x + b * y → d ≤ a * x + b * y) → (d ∣ a ∧ d ∣ b ∧ ∀ e, e ∣ a → e ∣ b → e ∣ d) := by
  hint (hidden := true) "Try `intro hd hform hmin`."
  intro hd hform hmin
  hint (hidden := true) "How could d fail to divide a? What would be left over? Division with remainder in ℤ: `Int.emod_nonneg n (h : d ≠ 0) : 0 ≤ n % d`, `Int.emod_lt_of_pos n (h : 0 < d) : n % d < d`, `Int.emod_add_mul_ediv n d : n % d + d * (n / d) = n` and `Int.dvd_of_emod_eq_zero : n % d = 0 → d ∣ n`."
  hint (hidden := true) "Divide a by d. The remainder r satisfies 0 ≤ r < d. Is r itself of the form ax + by?"
  hint (hidden := true) "Prove more: d divides every number au + bv. Its remainder is a(u - qx) + b(v - qy), so it can't be positive."
  hint (hidden := true) "Try `obtain ⟨x, y, hxy⟩ := hform`, then `have key : ∀ u v, d ∣ a * u + b * v`."
  obtain ⟨x, y, hxy⟩ := hform
  have key : ∀ u v, d ∣ a * u + b * v := by
    intro u v
    have h0 := Int.emod_nonneg (a * u + b * v) (by omega : d ≠ 0)
    have h1 := Int.emod_lt_of_pos (a * u + b * v) hd
    have h2 := Int.emod_add_mul_ediv (a * u + b * v) d
    have h3 : (a * u + b * v) % d = a * (u - (a * u + b * v) / d * x) + b * (v - (a * u + b * v) / d * y) := by
      have h5 : (a * u + b * v) / d * (a * x + b * y) = (a * u + b * v) / d * d := by rw [hxy]
      linarith
    apply Int.dvd_of_emod_eq_zero
    by_contra hne
    have h4 := hmin (u - (a * u + b * v) / d * x) (v - (a * u + b * v) / d * y) (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have := key 1 0
    rw [mul_one, mul_zero, add_zero] at this
    exact this
  · have := key 0 1
    rw [mul_one, mul_zero, zero_add] at this
    exact this
  · intro e ha hb
    rw [← hxy]
    exact dvd_add (ha.mul_right x) (hb.mul_right y)

/-!
# Conclusion
The plain form of the idea: divide, and notice that the remainder is again a combination. So the smallest positive combination is the gcd, and all combinations are its multiples.

# On paper
Say $d = ax + by$. We show that $d$ divides every combination $c = au + bv$.

Divide with remainder: $c = qd + r$ with $0 \le r < d$. Then
$$r = c - qd = a(u - qx) + b(v - qy)$$
is again a combination of $a$ and $b$. If $r > 0$, then $d \le r$ by the minimality of $d$, contradicting $r < d$. So $r = 0$ and $d \mid c$.

Taking $(u, v) = (1, 0)$ and $(0, 1)$ gives $d \mid a$ and $d \mid b$.

Finally, if $e \mid a$ and $e \mid b$, then $e \mid ax + by = d$.
-/
