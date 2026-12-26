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
id: gym-var-5.infinitely-many-coins
title: "Infinitely many coins"
difficulty: 3
tags: sets quantifiers
family: Only what the map can see
needs: functions
goal_form: intro h1 h2
---
-/

/-- Let $A$ be a set of sequences $s : \mathbb{N} \to \{0, 1\}$. Suppose that (1) if $s \in A$ and $t$ agrees with $s$ from some point on, then $t \in A$; and (2) there is $N$ such that if $s \in A$ and $t$ agrees with $s$ in the first $N$ terms, then $t \in A$. Then $A$ is empty or contains every sequence. -/
theorem var5_infinitely_many_coins (A : Set (ℕ → Bool)) :
    (∀ s ∈ A, ∀ t : ℕ → Bool, (∃ N, ∀ n ≥ N, s n = t n) → t ∈ A) → (∃ N, ∀ s ∈ A, ∀ t : ℕ → Bool, (∀ n < N, s n = t n) → t ∈ A) → A = ∅ ∨ A = Set.univ := by
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint (hidden := true) "Take one $s \\in A$ and any $t$. Can you get from $s$ to $t$ in two steps, one for each assumption?"
  hint (hidden := true) "Build a sequence that starts like $s$ and continues like $t$."
  hint (hidden := true) "The sequence is `fun n ↦ if n < N then s n else t n`. `ite_eq_left h` and `ite_eq_right h` evaluate the `if`."
  hint (hidden := true) "Try `obtain ⟨N, h2⟩ := h2`, `by_cases h : ∃ s, s ∈ A`."
  obtain ⟨N, h2⟩ := h2
  by_cases h : ∃ s, s ∈ A
  · right
    obtain ⟨s, hs⟩ := h
    ext t
    constructor
    · intro _
      exact Set.mem_univ t
    · intro _
      have hu : (fun n ↦ if n < N then s n else t n) ∈ A := by
        apply h2 s hs
        intro n hn
        exact (ite_eq_left hn).symm
      apply h1 _ hu t
      use N
      intro n hn
      have hn' : ¬ n < N := by omega
      exact ite_eq_right hn'
  · left
    ext s
    constructor
    · intro hs
      exact h ⟨s, hs⟩
    · intro hs
      exact False.elim hs

/-!
# Conclusion
The same idea as a set of points that depends on neither coordinate. Here the two "coordinates" of a sequence are its beginning and its end.

# On paper
Suppose $s \in A$, and let $t$ be any sequence. Let $u$ be the sequence with $u_n = s_n$ for $n < N$ and $u_n = t_n$ for $n \ge N$. By (2) $u \in A$, because $u$ agrees with $s$ in the first $N$ terms. By (1) $t \in A$, because $t$ agrees with $u$ from $N$ on.
-/
