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
id: gym-var-1.two-registers
title: "Two registers"
difficulty: 2
tags: recursion fibonacci induction
family: Strengthening the induction hypothesis
needs: strong-induction
---
-/

/-- The function `run n a b` has two registers, holding `a` and `b`. While `n` is not zero it
replaces `(a, b)` by `(b, a + b)` and decreases `n`. At the end it returns the first register. -/
def run : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | n + 1, a, b => run n b (a + b)

/-- The Fibonacci numbers. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- A program with two registers is defined by $\mathrm{run}(0, a, b) = a$ and $\mathrm{run}(n+1, a, b) = \mathrm{run}(n, b, a+b)$. Started with $0$ and $1$, it computes the Fibonacci numbers: $\mathrm{run}(n, 0, 1) = F_n$ for all $n \in \mathbb{N}$, where $F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_n + F_{n+1}$. -/
theorem gym_var1_two_registers (n : ℕ) : run n 0 1 = fib n := by
  hint (hidden := true) "Try the step of an induction on $n$. After one round the program is no longer in the state that the claim talks about."
  hint (hidden := true) "State a claim about the states which the program really passes through: registers $F_k$ and $F_{k+1}$."
  hint (hidden := true) "Prove $\\mathrm{run}(n, F_k, F_{k+1}) = F_{n+k}$ by induction on $n$, *for all* $k$ at once."
  hint (hidden := true) "Try `have key : ∀ n k, run n (fib k) (fib (k + 1)) = fib (n + k) := by ...`, and start with `intro n`, `induction n with` (no `intro k` yet)."
  have key : ∀ n k, run n (fib k) (fib (k + 1)) = fib (n + k) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [zero_add]
      rfl
    | succ m ih =>
      intro k
      have h := ih (k + 1)
      have e : fib (k + 1 + 1) = fib k + fib (k + 1) := rfl
      rw [e] at h
      rw [show m + 1 + k = m + (k + 1) by ring]
      exact h
  exact key n 0

/-!
# Conclusion
Before, the bound was sharpened. Here the claim is made more general instead: from one starting state to a whole family of them. The purpose is the same, a claim whose case $n$ can speak about the situation met in case $n+1$.

# On paper
*Claim:* for every $n$, for all $k$: $\mathrm{run}(n, F_k, F_{k+1}) = F_{n+k}$.

Induction on $n$, with "for all $k$" inside the claim. For $n = 0$: $\mathrm{run}(0, F_k, F_{k+1}) = F_k = F_{0+k}$. Suppose the claim holds for $m$ (and all $k$). Let $k \in \mathbb{N}$. Then
$$\mathrm{run}(m+1, F_k, F_{k+1}) = \mathrm{run}(m, F_{k+1}, F_k + F_{k+1}) = \mathrm{run}(m, F_{k+1}, F_{k+2}) = F_{m + (k+1)} = F_{(m+1)+k},$$
where the third equality is the hypothesis for $k+1$ instead of $k$. This proves the claim.

With $k = 0$, as $F_0 = 0$ and $F_1 = 1$: $\mathrm{run}(n, 0, 1) = F_n$.
-/
