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
id: gym-var-4.through-a-gap
title: "Through a gap"
family: The largest point that moves up
difficulty: 3
tags: fixed-points counterexamples rationals monotone
needs: functions inequalities
---

# Intro

The lemma `rat_sq_ne_two` above the statement is yours to use: no rational number has square $2$. Compare the statement with the one about a function on $[0, 1] ⊆ ℝ$.
-/

theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have h1 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hq : q * q.den = q.num := Rat.mul_den_eq_num q
    rw [← hq]
    rw [mul_pow, h]
  have h2 : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have h3 : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    zify
    rw [sq_abs]
    exact h2
  have h4 : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow (Dvd.intro _ h3.symm)
  obtain ⟨k, hk⟩ := h4
  have h5 : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at h3
    nlinarith
  have h6 : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow (Dvd.intro _ h5.symm)
  have h7 := Nat.dvd_gcd (Dvd.intro _ hk.symm) h6
  rw [q.reduced] at h7
  omega

/-- It is *not* true that every function $f : \mathbb{Q} \to \mathbb{Q}$ that maps $\{x \in \mathbb{Q} : 0 \le x \le 2\}$ into itself and is monotone there has a fixed point in this set. -/
theorem gym_var_4_through_a_gap :
    ¬ ∀ f : ℚ → ℚ, (∀ x, 0 ≤ x → x ≤ 2 → 0 ≤ f x ∧ f x ≤ 2) →
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 → f x ≤ f y) → ∃ p, 0 ≤ p ∧ p ≤ 2 ∧ f p = p := by
  hint (hidden := true) "Over the real numbers such an $f$ does have a fixed point. Where would you like it to be?"
  hint (hidden := true) "Look for a monotone function with rational values at rational points whose only positive fixed point is $√2$. The function may be a fraction."
  hint (hidden := true) "Try $f(x) = \\frac{ax + b}{x + a}$: a fixed point has $x^2 = b$. With $a = b = 2$, $f(x) = \\frac{2x + 2}{x + 2}$ is increasing, since $f(y) - f(x) = \\frac{2(y - x)}{(x + 2)(y + 2)}$."
  hint (hidden := true) "Try `intro h`, then `obtain ⟨p, hp0, hp2, hp⟩ := h (fun x => (2 * x + 2) / (x + 2)) ?_ ?_`."
  intro h
  have maps : ∀ x : ℚ, 0 ≤ x → x ≤ 2 →
      0 ≤ (2 * x + 2) / (x + 2) ∧ (2 * x + 2) / (x + 2) ≤ 2 := by
    intro x h0 _
    constructor
    · positivity
    · rw [div_le_iff₀ (by linarith)]
      linarith
  have mono : ∀ x y : ℚ, 0 ≤ x → x ≤ y → y ≤ 2 →
      (2 * x + 2) / (x + 2) ≤ (2 * y + 2) / (y + 2) := by
    intro x y h0 hxy _
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨p, hp0, _, hp⟩ := h (fun x => (2 * x + 2) / (x + 2)) maps mono
  have h1 : (2 * p + 2) / (p + 2) = p := hp
  rw [div_eq_iff (by linarith)] at h1
  exact rat_sq_ne_two p (by linarith)

/-!
# Conclusion
Monotonicity stayed, suprema went: $\{x \in \mathbb{Q} : x \le f(x)\}$ has no least upper bound in $\mathbb{Q}$, and the fixed point falls through the gap at $\sqrt 2$. So completeness of the order is what the theorem really needs.

# On paper
Let $f(x) = \dfrac{2x+2}{x+2}$ for rational $x \ge 0$ (elsewhere $f$ does not matter). The values are rational.

*$f$ maps $[0,2] \cap \mathbb{Q}$ into itself.* For $x \ge 0$, $f(x) \ge 0$, and $f(x) \le 2$ because $2x + 2 \le 2(x+2)$.

*$f$ is monotone.* For $0 \le x \le y$, cross-multiplying, $f(x) \le f(y)$ means $(2x+2)(y+2) \le (2y+2)(x+2)$, i.e. $2xy + 4x + 2y + 4 \le 2xy + 4y + 2x + 4$, i.e. $2x \le 2y$, which is true.

*No fixed point.* Suppose $f(p) = p$ with $p \in \mathbb{Q}$, $0 \le p \le 2$. Then $2p + 2 = p(p+2) = p^2 + 2p$, so $p^2 = 2$. But no rational number has square $2$.

So $f$ satisfies all the hypotheses and has no fixed point in the set, which refutes the statement.
-/
