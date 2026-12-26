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
id: gym-var-1.missing-permutation
title: "Listing the permutations"
difficulty: 3
tags: diagonal bijection
family: Diagonal arguments
needs: countable
---
# Intro
The lemma `exists_on_pairs`, proved above the statement, lets you define a function separately on even and odd numbers.
-/

/-- A function on $\mathbb{N}$ can be defined by giving its values at $2n$ and at $2n+1$ for each $n$. -/
theorem exists_on_pairs (a b : ℕ → ℕ) : ∃ g : ℕ → ℕ, ∀ n, g (2 * n) = a n ∧ g (2 * n + 1) = b n := by
  refine ⟨fun m => if m % 2 = 0 then a (m / 2) else b (m / 2), fun n => ⟨?_, ?_⟩⟩
  · simp
  · have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [h1, h2]

/-- Let $e_0, e_1, e_2, \dots$ be any functions $\mathbb{N} \to \mathbb{N}$. There is a bijection $g : \mathbb{N} \to \mathbb{N}$ with $g \neq e_n$ for every $n$. (So no list contains all the permutations of $\mathbb{N}$.) -/
theorem gym_var1_missing_permutation (e : ℕ → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, Function.Bijective g ∧ ∀ n, g ≠ e n := by
  hint (hidden := true) "You can't choose $g(n)$ freely for each $n$: $g$ must remain a bijection. Find infinitely many choices that don't disturb each other."
  hint (hidden := true) "Cut $\\mathbb{N}$ into the pairs $\\{2n, 2n+1\\}$. On each pair you may swap the two numbers or leave them."
  hint (hidden := true) "Swap the $n$-th pair exactly when $e_n(2n) = 2n$. Then $g(2n) \\neq e_n(2n)$, and $g(g(m)) = m$ for every $m$."
  hint (hidden := true) "Try `obtain ⟨g, hg⟩ := exists_on_pairs (fun n => if e n (2 * n) = 2 * n then 2 * n + 1 else 2 * n) (fun n => if e n (2 * n) = 2 * n then 2 * n else 2 * n + 1)`."
  obtain ⟨g, hg⟩ := exists_on_pairs
    (fun n => if e n (2 * n) = 2 * n then 2 * n + 1 else 2 * n)
    (fun n => if e n (2 * n) = 2 * n then 2 * n else 2 * n + 1)
  have twice : ∀ m, g (g m) = m := by
    intro m
    obtain ⟨n, hn | hn⟩ : ∃ n, m = 2 * n ∨ m = 2 * n + 1 := ⟨m / 2, by omega⟩
    · by_cases h : e n (2 * n) = 2 * n
      · simp [hn, hg, h]
      · simp [hn, hg, h]
    · by_cases h : e n (2 * n) = 2 * n
      · simp [hn, hg, h]
      · simp [hn, hg, h]
  use g
  constructor
  · constructor
    · intro a b hab
      rw [← twice a, hab, twice b]
    · intro m
      use g m
      exact twice m
  · intro n hgn
    have h0 := (hg n).1
    rw [hgn] at h0
    by_cases h : e n (2 * n) = 2 * n
    · simp [h] at h0
    · simp [h] at h0

/-!
# Conclusion
The diagonal of the first problem, with a second idea: the object built must be a bijection, so a single value can't be changed alone. Independent swaps give one free yes/no choice for each $n$, which is all a diagonal argument ever needs.

# On paper
For each $n$: if $e_n(2n) = 2n$, let $g$ swap $2n$ and $2n+1$. Otherwise let $g$ fix both. Every natural number is in exactly one pair $\{2n, 2n+1\}$, so $g : \mathbb{N} \to \mathbb{N}$ is defined.

*Bijective.* On each pair $g$ is either a swap or the identity, and in both cases $g(g(m)) = m$. So $g(g(m)) = m$ for all $m$. If $g(a) = g(b)$, then $a = g(g(a)) = g(g(b)) = b$: $g$ is injective. Each $m$ is $g(g(m))$, a value of $g$: $g$ is surjective.

*Not on the list.* Fix $n$. If $e_n(2n) = 2n$, then $g(2n) = 2n+1 \neq e_n(2n)$. If $e_n(2n) \neq 2n$, then $g(2n) = 2n \neq e_n(2n)$. In both cases $g$ and $e_n$ differ at $2n$, so $g \neq e_n$.
-/
