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
id: gym-var-1.endless-chains
title: "Endless chains"
difficulty: 3
tags: logic quantifiers
family: Diagonal arguments
needs: functions
---
-/

/-- Let $R$ be a relation on a set $X$. An endless chain from $x$ is a sequence $s : \mathbb{N} \to X$ with $s_0 = x$ and $R(s_n, s_{n+1})$ for every $n$. There is no $b \in X$ such that for all $x \in X$, $R(b, x)$ holds if and only if there is no endless chain from $x$. -/
theorem gym_var1_endless_chains {X : Type} (R : X → X → Prop) :
    ¬ ∃ b, ∀ x, R b x ↔ ¬ ∃ s : ℕ → X, s 0 = x ∧ ∀ n, R (s n) (s (n + 1)) := by
  hint (hidden := true) "Suppose there is such a $b$. Is there an endless chain from $b$?"
  hint (hidden := true) "If $b = s_0, s_1, s_2, \\dots$ is endless, then what starts at $s_1$? And what does $R(b, s_1)$ say?"
  hint (hidden := true) "So there is no endless chain from $b$, hence $R(b,b)$. Build an endless chain out of that."
  hint (hidden := true) "Try `rintro ⟨b, hb⟩`."
  rintro ⟨b, hb⟩
  have hnone : ¬ ∃ s : ℕ → X, s 0 = b ∧ ∀ n, R (s n) (s (n + 1)) := by
    rintro ⟨s, hs0, hs⟩
    have h1 : R b (s 1) := by
      rw [← hs0]
      exact hs 0
    apply (hb (s 1)).mp h1
    use fun n => s (n + 1)
    constructor
    · rfl
    · intro n
      exact hs (n + 1)
  have hbb : R b b := (hb b).mpr hnone
  apply hnone
  use fun _ => b
  constructor
  · rfl
  · intro n
    exact hbb

/-!
# Conclusion
"In no cycle of length two" became "on no infinite path". The skeleton is the same: $b$ must avoid the property, so it relates to itself, so it has the property. The new step is shifting a sequence. For sets and $\ni$ this is Mirimanoff's paradox.

# On paper
Suppose such a $b$ exists.

There is no endless chain from $b$. Suppose $s$ were one, so $s_0 = b$ and $R(s_n, s_{n+1})$ for all $n$. Then $R(b, s_1)$, so by the property of $b$ there is no endless chain from $s_1$. But $t_n = s_{n+1}$ is one: $t_0 = s_1$ and $R(t_n, t_{n+1})$ for all $n$, because $R(s_{n+1}, s_{n+2})$. Contradiction.

Therefore the property of $b$, applied to $x = b$, gives $R(b,b)$. Now the constant sequence $s_n = b$ has $s_0 = b$ and $R(s_n, s_{n+1})$ for all $n$, so it is an endless chain from $b$. This contradicts the previous paragraph. Hence there is no such $b$.
-/
