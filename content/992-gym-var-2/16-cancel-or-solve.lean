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
id: gym-var-2.cancel-or-solve
title: Cancelling and solving
difficulty: 3
family: Cancelling in a product
tags: modular gcd number-theory
needs: modular
goal_form: intro hn hbez
---
-/

/-- Let $a, n \in \mathbb{Z}$ with $n \neq 0$. Then $a$ can be cancelled modulo $n$ (that is, $ax \equiv ay$ implies $x \equiv y \pmod n$, for all $x, y$) if and only if $ax \equiv c \pmod n$ has a solution $x$ for every $c$. Bézout's lemma is the hypothesis `hbez`: a common divisor $g$ of $a$ and $n$ (such as their gcd) is a combination $au + nv$. -/
theorem gym_var2_cancel_or_solve (a n : ℤ) :
    n ≠ 0 → (∃ g a' n' u v : ℤ, a = g * a' ∧ n = g * n' ∧ g = a * u + n * v) → ((∀ x y, n ∣ a * x - a * y → n ∣ x - y) ↔ ∀ c, ∃ x, n ∣ a * x - c) := by
  hint (hidden := true) "Try `intro hn hbez`."
  intro hn hbez
  hint (hidden := true) "Both sides are equivalent to a third, simpler condition on a and n. Which one? Test a = 4 with n = 6 and n = 9."
  hint (hidden := true) "Each side says that a and n are coprime. If instead g = gcd(a, n) > 1, find x with n ∣ ax but not n ∣ x."
  hint (hidden := true) "For ⇒: with a = ga' and n = gn', n divides a·n'. Cancel a to get n ∣ n', so g is ±1. For ⇐: solve ax ≡ 1 and multiply by it."
  hint (hidden := true) "Try `constructor`, then in the first direction `intro h c` and `obtain ⟨g, a', n', u, v, ha, hn', hbez⟩ := hbez`."
  constructor
  · intro h c
    obtain ⟨g, a', n', u, v, ha, hn', hbez⟩ := hbez
    have h1 : n ∣ n' - 0 := h n' 0 ⟨a', by
      calc a * n' - a * 0 = g * a' * n' := by rw [← ha]; ring
        _ = g * n' * a' := by ring
        _ = n * a' := by rw [← hn']⟩
    obtain ⟨t, ht⟩ := h1
    have hn0 : n' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hn'
      exact hn hn'
    have hg : g * t = 1 := by
      rw [sub_zero, hn'] at ht
      have h3 : n' * (g * t - 1) = 0 := by
        have h4 : n' * (g * t) = g * n' * t := by ring
        rw [mul_sub, mul_one]
        linarith
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 hn0
      · linarith
    refine ⟨u * t * c, -(v * t * c), ?_⟩
    have h2 : c = (a * u + n * v) * t * c := by rw [← hbez, hg, one_mul]
    linarith
  · intro h x y hxy
    obtain ⟨b, hb⟩ := h 1
    have h1 : n ∣ b * (a * x - a * y) := hxy.mul_left b
    have h2 : n ∣ (a * b - 1) * (x - y) := hb.mul_right (x - y)
    have h3 := dvd_sub h1 h2
    rw [show b * (a * x - a * y) - (a * b - 1) * (x - y) = x - y by ring] at h3
    exact h3

/-!
# Conclusion
The general statement behind all cancelling: $a$ cancels modulo $n$ exactly when $\gcd(a, n) = 1$, which is exactly when $a$ has an inverse. Before, coprimality was given; now you had to see that nothing weaker works.

# On paper
($\Leftarrow$) Choose $b$ with $ab \equiv 1 \pmod n$. If $ax \equiv ay$, then multiplying by $b$ gives $x \equiv bax \equiv bay \equiv y$.

($\Rightarrow$) Suppose $a$ can be cancelled, and let $g = au + nv$ be a common divisor of $a$ and $n$, with $a = ga'$, $n = gn'$. Then $n' \neq 0$ because $n \ne 0$. We have
$$a \cdot n' = ga'n' = a'n \equiv 0 = a \cdot 0 \pmod n,$$
so cancelling $a$ gives $n' \equiv 0$, say $n' = nt = gn't$. Dividing by $n' \neq 0$, $gt = 1$. Then for any $c$, $x = utc$ satisfies $ax = (g - nv)tc = c - nvtc \equiv c \pmod n$.
-/
