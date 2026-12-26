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
id: gym-counting.odd-parts
title: Pairs into naturals
difficulty: 3
tags: countability induction
needs: injections peano
---
-/

/-- The map $(a, b) \mapsto 2^a(2b+1)$ is an injection $\mathbb{N} \times \mathbb{N} \to \mathbb{N}$, so $\mathbb{N} \times \mathbb{N}$ is countable. -/
theorem gym_odd_parts : Function.Injective (fun p : ℕ × ℕ => 2 ^ p.1 * (2 * p.2 + 1)) := by
  hint (hidden := true) "Prove a stronger statement by induction on $a$, for every $c$: if $2^a(2b+1) = 2^c(2d+1)$ then $a = c$ and $b = d$. When exactly one exponent is $0$, one side is odd and the other even."
  hint (hidden := true) "`omega` cannot see inside `2 ^ c * ...`. First rewrite `2 ^ (c + 1) * (2 * d + 1)` as `2 * (2 ^ c * (2 * d + 1))` (a `have` proved by `ring`)."
  hint (hidden := true) "Try `have key : ∀ b d a c : ℕ, 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) → a = c ∧ b = d := by ...`."
  have key : ∀ b d a c : ℕ, 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) → a = c ∧ b = d := by
    intro b d a
    induction a with
    | zero =>
      intro c h
      cases c with
      | zero =>
        rw [pow_zero] at h
        omega
      | succ c =>
        have e : 2 ^ (c + 1) * (2 * d + 1) = 2 * (2 ^ c * (2 * d + 1)) := by ring
        rw [pow_zero, e] at h
        omega
    | succ a ih =>
      intro c h
      cases c with
      | zero =>
        have e : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
        rw [pow_zero, e] at h
        omega
      | succ c =>
        have e1 : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
        have e2 : 2 ^ (c + 1) * (2 * d + 1) = 2 * (2 ^ c * (2 * d + 1)) := by ring
        rw [e1, e2] at h
        obtain ⟨hac, hbd⟩ := ih c (by omega)
        exact ⟨by rw [hac], hbd⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨hac, hbd⟩ := key b d a c h
  rw [hac, hbd]

/-!
# On paper
We show by induction on $a$ that for all $c$, $2^a(2b+1) = 2^c(2d+1)$ implies $a = c$ and $b = d$.
If $a = c = 0$, then $2b + 1 = 2d + 1$, so $b = d$. If exactly one of $a, c$ is $0$, one side is
odd and the other even: impossible. If $a = a' + 1$ and $c = c' + 1$, halve both sides to get
$2^{a'}(2b+1) = 2^{c'}(2d+1)$; by the hypothesis for $a'$, $a' = c'$ and $b = d$. So the map is
injective, and $\mathbb{N} \times \mathbb{N}$ injects into $\mathbb{N}$.
-/
