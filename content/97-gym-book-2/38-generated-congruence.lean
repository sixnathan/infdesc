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
id: gym-book-2.generated-congruence
title: Generating congruence
difficulty: 3
tags: equivalence-relations congruence
needs: equivalence-relations finite-sets
---

# Intro

$x \sim_R y$ if there is a chain $x = a_0, a_1, \dots, a_k = y$ where each step $a_i, a_{i+1}$ is related by $R$ one way or the other.
-/

/-- `Gen R x y`: a chain `a 0 = x, …, a k = y` whose consecutive terms are related by `R` in some direction. -/
def Gen {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, ∃ a : ℕ → X, a 0 = x ∧ a k = y ∧ ∀ i < k, R (a i) (a (i + 1)) ∨ R (a (i + 1)) (a i)

/-- Fix $n \in \mathbb{Z}$ and let $x \mathrel{R} y \iff y = x + n$ on $\mathbb{Z}$. Then $\sim_R$ is congruence modulo $n$. (Book, Exercise 5.E.7) -/
theorem gym_book2_generated_congruence (n x y : ℤ) :
    Gen (fun x y : ℤ => y = x + n) x y ↔ x ≡ y [ZMOD n] := by
  hint (hidden := true) "Along a chain each step changes the value by $\\pm n$, so $n \\mid a_j - a_0$ by induction. Conversely if $y - x = cn$, step by $n$ (or $-n$) $|c|$ times. The sign of `c` splits with `Int.eq_nat_or_neg c : ∃ m : ℕ, c = m ∨ c = -m`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]` and then `constructor`. For ⇒, prove `∀ j ≤ k, n ∣ a j - a 0` by induction on `j`."
  hint (hidden := true) "For ⇐, take `obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg c` and use the chain `fun i => x + i * n` or `fun i => x - i * n` of length `m`."
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, a, rfl, rfl, hs⟩
    have h : ∀ j ≤ k, n ∣ a j - a 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        simp
      | succ j ih =>
        intro hj
        obtain ⟨c, hc⟩ := ih (by omega)
        rcases hs j (by omega) with h | h
        · use c + 1
          rw [h]
          linarith
        · use c - 1
          linarith
    exact h k le_rfl
  · rintro ⟨c, hc⟩
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg c
    · use m
      use fun i => x + i * n
      refine ⟨by simp, by rw [hm] at hc; linarith, ?_⟩
      intro i _
      left
      push_cast
      ring
    · use m
      use fun i => x - i * n
      refine ⟨by simp, by rw [hm] at hc; linarith, ?_⟩
      intro i _
      right
      push_cast
      ring

/-!
# On paper
($\Rightarrow$) Let $a_0, \dots, a_k$ be a chain from $x$ to $y$. Each step has $a_{i+1} = a_i + n$ or $a_i = a_{i+1} + n$, so $a_{i+1} - a_i = \pm n$. By induction $n \mid a_j - a_0$ for each $j \le k$; for $j = k$, $n \mid y - x$, that is $x \equiv y \pmod n$.

($\Leftarrow$) Suppose $y - x = cn$. If $c = m \ge 0$, the chain $a_i = x + in$ ($0 \le i \le m$) goes from $x$ to $y$ with $a_{i+1} = a_i + n$. If $c = -m < 0$, the chain $a_i = x - in$ works, with $a_i = a_{i+1} + n$.
-/
