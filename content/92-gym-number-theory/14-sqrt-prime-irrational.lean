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
id: gym-number-theory.sqrt-prime-irrational
title: "Square roots of primes"
difficulty: 3
tags: primes descent irrationality
needs: primes strong-induction
goal_form: intro hp
---
-/

/-- If $p$ is prime, there are no $a, b \in \mathbb{N}$ with $b > 0$ and $a^2 = p b^2$. (So $\sqrt p$ is irrational.) -/
theorem gym_nt_sqrt_prime_irrational (p : ℕ) :
    p.Prime → (¬ ∃ a b : ℕ, 0 < b ∧ a ^ 2 = p * b ^ 2) := by
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint (hidden := true) "Infinite descent: from a solution $(a, b)$ build one with a smaller $b$. Then $p \\mid a$, $a = pc$, $pc^2 = b^2$, so $p \\mid b$, $b = pd$ and $c^2 = pd^2$."
  hint (hidden := true) "Strong induction on `b`, keeping `a` general. Cancel a factor `p` with `Nat.eq_of_mul_eq_mul_left hp.pos`."
  hint (hidden := true) "Try `rintro ⟨a, b, hb, h⟩`, then `induction b using Nat.strong_induction_on generalizing a with | _ b ih => …`."
  rintro ⟨a, b, hb, h⟩
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    have ha : p ∣ a := hp.dvd_of_dvd_pow (Dvd.intro _ h.symm)
    obtain ⟨c, rfl⟩ := ha
    have h1 : p * c ^ 2 = b ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← h]
      ring
    have hb' : p ∣ b := hp.dvd_of_dvd_pow (Dvd.intro _ h1)
    obtain ⟨d, rfl⟩ := hb'
    have hd : 0 < d := Nat.pos_of_mul_pos_left hb
    have h2 : c ^ 2 = p * d ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [h1]
      ring
    have hlt : d < p * d := by
      have := hp.two_le
      nlinarith
    exact ih d hlt c hd h2

/-!
# On paper
Suppose solutions exist and take one with $b > 0$ least. Since $p \mid pb^2 = a^2$, Euclid's lemma gives
$p \mid a$; write $a = pc$. Then $p^2c^2 = pb^2$, so $pc^2 = b^2$ and likewise $p \mid b$; write $b = pd$
with $d > 0$. Then $p c^2 = p^2 d^2$, so $c^2 = p d^2$: a solution $(c, d)$ with $0 < d < pd = b$,
contradicting minimality. If $\sqrt p = a/b$ then $a^2 = pb^2$, so $\sqrt p$ is irrational.
-/
