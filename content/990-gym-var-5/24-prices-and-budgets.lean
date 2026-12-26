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
id: gym-var-5.prices-and-budgets
title: "Prices and budgets"
difficulty: 3
tags: orders
family: Undoing a step
needs: numbers
goal_form: intro h
---
-/

/-- $q$ tickets cost $p(q)$ euros, and $b(n)$ is the number of tickets you can afford with $n$ euros. So for all $q, n \in \mathbb{N}$: $p(q) \le n$ if and only if $q \le b(n)$. Then (1) with more money you can afford at least as many tickets, and (2) $b(p(b(n))) = b(n)$ for all $n$. -/
theorem var5_prices_and_budgets (p b : ℕ → ℕ) :
    (∀ q n, p q ≤ n ↔ q ≤ b n) → ((∀ m n, m ≤ n → b m ≤ b n) ∧ ∀ n, b (p (b n)) = b n) := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "The only thing you know is $h$. Put something into it that makes one side obviously true."
  hint (hidden := true) "$b(n) \\le b(n)$ gives $p(b(n)) \\le n$. $p(q) \\le p(q)$ gives $q \\le b(p(q))$."
  hint (hidden := true) "Try `have down : ∀ n, p (b n) ≤ n := fun n ↦ (h _ n).mpr le_rfl` and `have up : ∀ q, q ≤ b (p q) := fun q ↦ (h q _).mp le_rfl`."
  have down : ∀ n, p (b n) ≤ n := fun n ↦ (h _ n).mpr le_rfl
  have up : ∀ q, q ≤ b (p q) := fun q ↦ (h q _).mp le_rfl
  have mono : ∀ m n, m ≤ n → b m ≤ b n := by
    intro m n hmn
    apply (h _ n).mp
    exact le_trans (down m) hmn
  constructor
  · exact mono
  · intro n
    apply le_antisymm
    · exact mono _ _ (down n)
    · exact up (b n)

/-!
# Conclusion
$f[A] \subseteq B \iff A \subseteq f^{-1}[B]$ has the same shape, with $\subseteq$ for $\le$. The same proof gives $f^{-1}[f[f^{-1}[B]]] = f^{-1}[B]$.

# On paper
From $b(n) \le b(n)$: $p(b(n)) \le n$. From $p(q) \le p(q)$: $q \le b(p(q))$. (1) Let $m \le n$. Then $p(b(m)) \le m \le n$, so $b(m) \le b(n)$. (2) By (1) and $p(b(n)) \le n$: $b(p(b(n))) \le b(n)$. And $q \le b(p(q))$ for $q = b(n)$ is the other inequality.
-/
