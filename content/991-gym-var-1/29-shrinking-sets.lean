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
id: gym-var-1.shrinking-sets
title: "Shrinking sets"
difficulty: 3
tags: quantifiers sets counterexample
family: The order of the quantifiers
needs: sets peano
---
-/

/-- Let $A_0 \supseteq A_1 \supseteq A_2 \supseteq \cdots$ be nonempty subsets of $\mathbb{N}$. (1) If $A_0$ has an upper bound, then some $x$ belongs to every $A_n$. (2) Without the upper bound this is false in general. -/
theorem gym_var1_shrinking_sets :
    (∀ A : ℕ → Set ℕ, (∀ n, A (n + 1) ⊆ A n) → (∀ n, ∃ x, x ∈ A n) → (∃ M, ∀ x ∈ A 0, x ≤ M) →
      ∃ x, ∀ n, x ∈ A n) ∧
    ¬ ∀ A : ℕ → Set ℕ, (∀ n, A (n + 1) ⊆ A n) → (∀ n, ∃ x, x ∈ A n) → ∃ x, ∀ n, x ∈ A n := by
  hint (hidden := true) "You know $\\forall n\\, \\exists x$ and want $\\exists x\\, \\forall n$. What does the negation of the conclusion say about each single $x$?"
  hint (hidden := true) "(1) If no $x$ is in every $A_n$, each $x$ drops out at some point, and then it stays out. How many $x$ have to drop out before a set is empty? (2) Each $x$ must drop out, but there must always be some left."
  hint (hidden := true) "(1) Show by induction on $m$: there is an $n$ such that no $x < m$ is in $A_n$. Use $m = M + 1$. (2) $A_n = \\{x \\mid x \\geq n\\}$."
  hint (hidden := true) "Try `constructor`, `intro A hA hne hM`, and first prove `have mono : ∀ n k, A (n + k) ⊆ A n` by induction on `k`. Then `by_contra hno`."
  constructor
  · intro A hA hne hM
    obtain ⟨M, hM⟩ := hM
    have mono : ∀ n k, A (n + k) ⊆ A n := by
      intro n k
      induction k with
      | zero =>
        intro x hx
        exact hx
      | succ k ih =>
        intro x hx
        exact ih (hA (n + k) hx)
    by_contra hno
    push Not at hno
    have out : ∀ m, ∃ n, ∀ x < m, x ∉ A n := by
      intro m
      induction m with
      | zero =>
        use 0
        intro x hx
        omega
      | succ m ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨k, hk⟩ := hno m
        use n + k
        intro x hx hxA
        by_cases hxm : x < m
        · exact hn x hxm (mono n k hxA)
        · have hxm' : x = m := by omega
          apply hk
          apply mono k n
          rw [add_comm k n, ← hxm']
          exact hxA
    obtain ⟨n, hn⟩ := out (M + 1)
    obtain ⟨x, hx⟩ := hne n
    have hx0 : x ∈ A 0 := by
      apply mono 0 n
      rw [zero_add]
      exact hx
    have hxM := hM x hx0
    exact hn x (by omega) hx
  · intro H
    obtain ⟨x, hx⟩ := H (fun n => {x | n ≤ x})
      (by
        intro n x hx
        have h : n + 1 ≤ x := hx
        have h' : n ≤ x := by omega
        exact h')
      (by
        intro n
        use n
        exact le_refl n)
    have h : x + 1 ≤ x := hx (x + 1)
    omega

/-!
# Conclusion
A finite swap in disguise: "$x$ has dropped out of $A_n$" is permanent in $n$, and there are only finitely many $x$. So if each drops out at some time, all are out at one time. Without the bound there are infinitely many $x$, and the swap fails.

# On paper
(1) From $A_{n+1} \subseteq A_n$ it follows by induction that $A_m \subseteq A_n$ whenever $m \geq n$. Let $M$ be an upper bound of $A_0$, and suppose no $x$ belongs to every $A_n$.

*Claim:* for every $m$ there is $n$ such that no $x < m$ belongs to $A_n$. For $m = 0$ there is nothing to show. Given $n$ for $m$, choose $k$ with $m \notin A_k$. Since $A_{n+k} \subseteq A_n$ and $A_{n+k} \subseteq A_k$, no $x < m$ and not $m$ itself belongs to $A_{n+k}$. This is the claim for $m+1$.

Take $n$ from the claim for $m = M + 1$. Every element of $A_n \subseteq A_0$ is at most $M$, and no $x \leq M$ is in $A_n$. So $A_n = \emptyset$, a contradiction.

(2) Let $A_n = \{x \in \mathbb{N} : x \geq n\}$. These sets are nonempty ($n \in A_n$) and decreasing. But $x \notin A_{x+1}$ for every $x$, so no $x$ belongs to all of them.
-/
