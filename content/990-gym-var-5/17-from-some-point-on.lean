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
id: gym-var-5.from-some-point-on
title: "From some point on"
difficulty: 2
tags: quantifiers counterexamples
family: One witness for both
needs: numbers
---
-/

/-- (1) If $P(n)$ holds for all large enough $n$, and $Q(n)$ holds for all large enough $n$, then both hold together for all large enough $n$. (2) It is not true for all $P$ and $Q$ that if $P(n)$ holds for infinitely many $n$, and $Q(n)$ for infinitely many $n$, then both hold together for infinitely many $n$. -/
theorem var5_from_some_point_on :
    (∀ P Q : ℕ → Prop, (∃ N, ∀ n ≥ N, P n) → (∃ N, ∀ n ≥ N, Q n) → ∃ N, ∀ n ≥ N, P n ∧ Q n) ∧
    ¬ ∀ P Q : ℕ → Prop, (∀ N, ∃ n ≥ N, P n) → (∀ N, ∃ n ≥ N, Q n) → ∀ N, ∃ n ≥ N, P n ∧ Q n := by
  hint (hidden := true) "(1) You are given two numbers $N$. Find one that serves both. (2) Two properties that take turns."
  hint (hidden := true) "(1) $N_1 + N_2$. (2) Even and odd."
  hint (hidden := true) "Try `constructor`, `rintro P Q ⟨M, hM⟩ ⟨N, hN⟩`, `use M + N`. For (2), use `h` for `fun n ↦ n % 2 = 0` and `fun n ↦ n % 2 = 1`."
  constructor
  · rintro P Q ⟨M, hM⟩ ⟨N, hN⟩
    use M + N
    intro n hn
    exact ⟨hM n (by omega), hN n (by omega)⟩
  · intro h
    have even : ∀ N, ∃ n ≥ N, n % 2 = 0 := by
      intro N
      exact ⟨2 * N, by omega, by omega⟩
    have odd : ∀ N, ∃ n ≥ N, n % 2 = 1 := by
      intro N
      exact ⟨2 * N + 1, by omega, by omega⟩
    obtain ⟨n, _, h1, h2⟩ := h (fun n ↦ n % 2 = 0) (fun n ↦ n % 2 = 1) even odd 0
    have h1' : n % 2 = 0 := h1
    have h2' : n % 2 = 1 := h2
    omega

/-!
# Conclusion
Two witnesses can be merged when a larger one is always as good. That is true of "from $N$ on", and false of "at some $n \ge N$".

# On paper
(1) Let $P(n)$ hold for $n \ge M$ and $Q(n)$ for $n \ge N$. For $n \ge M + N$ both hold. (2) Let $P(n)$ be "$n$ is even" and $Q(n)$ "$n$ is odd". Both hold for infinitely many $n$, but no $n$ has both.
-/
