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
id: gym-var-1.rows-and-operations
title: "Which operations are dangerous?"
difficulty: 3
tags: diagonal logic counterexample
family: Diagonal arguments
needs: countable
---
-/

/-- Read $f : \mathbb{N} \times \mathbb{N} \to \{\text{true}, \text{false}\}$ as a table; its diagonal is $n \mapsto f(n,n)$. (1) If the negation of every row is again a row, then the diagonal is not a row. (2) This fails if "negation" is replaced by "and" and "or": there is a table with pairwise different rows, in which the conjunction and the disjunction of any two rows are rows, and whose diagonal is a row. -/
theorem gym_var1_dangerous_operations :
    (∀ f : ℕ → ℕ → Prop, (∀ a, ∃ b, ∀ n, f b n ↔ ¬ f a n) → ¬ ∃ d, ∀ n, f d n ↔ f n n) ∧
    ∃ f : ℕ → ℕ → Prop, (∀ a b, (∀ n, f a n ↔ f b n) → a = b) ∧
      (∀ a b, ∃ c, ∀ n, f c n ↔ (f a n ∧ f b n)) ∧
      (∀ a b, ∃ c, ∀ n, f c n ↔ (f a n ∨ f b n)) ∧
      ∃ d, ∀ n, f d n ↔ f n n := by
  hint (hidden := true) "(1) If the diagonal is row $d$, which other row must exist? (2) You want rows that are closed under \"and\" and \"or\". Which families of subsets of $\\mathbb{N}$ are closed under intersection and union for a simple reason?"
  hint (hidden := true) "(1) Compare the negation of row $d$ with the diagonal, at its own index. (2) If any two rows are comparable, then \"and\" and \"or\" give back one of the two."
  hint (hidden := true) "(2) Let row $a$ be true at the columns $n < a$. Which row is the diagonal?"
  hint (hidden := true) "Try `constructor`, and in the second part `use fun a n => n < a`."
  constructor
  · intro f hneg hdiag
    obtain ⟨d, hd⟩ := hdiag
    obtain ⟨b, hb⟩ := hneg d
    have h1 := hb b
    have h2 := hd b
    tauto
  · use fun a n => n < a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b h
      have h1 := h a
      have h2 := h b
      omega
    · intro a b
      use min a b
      intro n
      exact lt_min_iff
    · intro a b
      use max a b
      intro n
      exact lt_max_iff
    · use 0
      intro n
      simp

/-!
# Conclusion
Before, *every* function was a row. Here we see what was really used: that the rows are closed under one map without a fixed point. "And" and "or" can return what they are given, so they do no harm, even with infinitely many different rows.

# On paper
(1) Suppose row $d$ is the diagonal: $f(d,n) \iff f(n,n)$ for all $n$. By hypothesis the negation of row $d$ is some row $b$: $f(b,n) \iff \neg f(d,n)$ for all $n$. At $n = b$: $f(b,b) \iff \neg f(d,b) \iff \neg f(b,b)$, which is impossible.

(2) Let $f(a,n)$ be true exactly when $n < a$.

- Different rows: if rows $a$ and $b$ agree, then at $n = a$ we get $\neg(a < b)$, as $a < a$ is false, and at $n = b$ we get $\neg(b < a)$. So $a = b$.
- And: $n < a$ and $n < b$ if and only if $n < \min(a,b)$, so the conjunction is row $\min(a,b)$.
- Or: $n < a$ or $n < b$ if and only if $n < \max(a,b)$, so the disjunction is row $\max(a,b)$.
- Diagonal: $n < n$ is never true, so the diagonal is false everywhere, and that is row $0$.
-/
