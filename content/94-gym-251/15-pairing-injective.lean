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
id: gym-251.pairing-injective
title: A pairing function
difficulty: 3
tags: countability induction
---
-/

/-- The map $(a, b) \mapsto 2^a(2b+1)$ from $\mathbb{N} \times \mathbb{N}$ to $\mathbb{N}$ is injective: if $2^a(2b+1) = 2^c(2d+1)$ then $a = c$ and $b = d$. -/
theorem gym_251_pairing_injective (a b c d : ℕ) (h : 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1)) :
    a = c ∧ b = d := by
  hint (hidden := true) "Induct on `a` for every `c`, and split `c` into `0` and `c + 1`. If exactly one exponent is $0$, one side is odd and the other even; if both are positive, cancel a factor $2$."
  hint (hidden := true) "For the parity cases, `2 ∣ 2 ^ c * 2 * (2 * d + 1)` (after `rw [pow_succ] at h`) and `omega`; when both are positive, `linarith` halves `h`."
  hint (hidden := true) "Try `induction a generalizing c with`."
  induction a generalizing c with
  | zero =>
    cases c with
    | zero =>
      simp at h
      omega
    | succ c =>
      exfalso
      rw [pow_succ] at h
      have : 2 ∣ 2 ^ c * 2 * (2 * d + 1) := ⟨2 ^ c * (2 * d + 1), by ring⟩
      rw [← h] at this
      omega
  | succ a ih =>
    cases c with
    | zero =>
      exfalso
      rw [pow_succ] at h
      have : 2 ∣ 2 ^ a * 2 * (2 * b + 1) := ⟨2 ^ a * (2 * b + 1), by ring⟩
      rw [h] at this
      omega
    | succ c =>
      rw [pow_succ, pow_succ] at h
      have h' : 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) := by linarith
      obtain ⟨h1, h2⟩ := ih c h'
      exact ⟨by omega, h2⟩

/-!
# On paper
Induct on $a$, for all $c$. If $a = c = 0$, then $2b + 1 = 2d + 1$, so $b = d$. If exactly one of $a, c$ is $0$, one side is odd and the other is a multiple of $2$: impossible. If $a = a' + 1$ and $c = c' + 1$, divide by $2$: $2^{a'}(2b+1) = 2^{c'}(2d+1)$, so by the induction hypothesis $a' = c'$ and $b = d$, hence $a = c$. So $\mathbb{N} \times \mathbb{N}$ injects into $\mathbb{N}$ and is countable.
-/
