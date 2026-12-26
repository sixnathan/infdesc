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
id: gym-251.generated-multiples
title: A generated set
difficulty: 1
tags: inductive-sets induction
needs: inductive-sets
goal_form: intro h
---

# Intro

`Gen3 n` says $n \in S$. Its rules are its constructors, and `induction h` on `h : Gen3 n` gives one case per rule.
-/

/-- The smallest set containing `0` and closed under `n ↦ n + 6` and `n ↦ n + 9`. -/
inductive Gen3 : ℕ → Prop
  | zero : Gen3 0
  | six {n : ℕ} : Gen3 n → Gen3 (n + 6)
  | nine {n : ℕ} : Gen3 n → Gen3 (n + 9)

/-- Let $S \subseteq \mathbb{N}$ be the smallest set with $0 \in S$ and $n + 6, n + 9 \in S$ whenever $n \in S$. Every element of $S$ is divisible by $3$. -/
theorem gym_251_generated_multiples (n : ℕ) :
    Gen3 n → 3 ∣ n := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Use induction on how `n` got into the set: one case per rule."
  hint (hidden := true) "Try `induction h with`, then `| zero => ...`, `| six _ ih => ...`, `| nine _ ih => ...`."
  induction h with
  | zero => norm_num
  | six _ ih => omega
  | nine _ ih => omega

/-!
# On paper
By structural induction on the rules. $3 \mid 0$. If $3 \mid n$, say $n = 3k$, then $n + 6 = 3(k + 2)$ and $n + 9 = 3(k + 3)$ are divisible by $3$. So the set of multiples of $3$ contains $0$ and is closed under both rules; since $S$ is the smallest such set, every element of $S$ is a multiple of $3$.
-/
