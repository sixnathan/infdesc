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
id: gym-251.coin-monovariant
title: A process that stops
difficulty: 2
tags: monovariants invariants
needs: inductive-sets
goal_form: intro h
---
-/

/-- `Run a₀ b₀ k a b`: starting from `a₀` gold and `b₀` silver coins, `k` steps can reach `a` gold
and `b` silver coins. -/
inductive Run (a₀ b₀ : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Run a₀ b₀ 0 a₀ b₀
  | spend {k a b : ℕ} : Run a₀ b₀ k a (b + 1) → Run a₀ b₀ (k + 1) a b
  | change {k a b : ℕ} : Run a₀ b₀ k (a + 1) b → Run a₀ b₀ (k + 1) a (b + 10)

/-- A jar starts with $a_0$ gold and $b_0$ silver coins. Each step either removes a silver coin, or swaps a gold coin for ten silver coins. Any run of $k$ steps has $k \le 11 a_0 + b_0$: the process always stops. -/
theorem gym_251_coin_monovariant (a₀ b₀ k a b : ℕ) :
    Run a₀ b₀ k a b → k ≤ 11 * a₀ + b₀ := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Find a quantity of the jar that drops by at least $1$ at each step. Gold should count for more than ten silver."
  hint (hidden := true) "Prove `k + 11 * a + b ≤ 11 * a₀ + b₀` by induction on `h`; each case is `omega`."
  hint (hidden := true) "Try `have key : k + 11 * a + b ≤ 11 * a₀ + b₀ := by`."
  have key : k + 11 * a + b ≤ 11 * a₀ + b₀ := by
    induction h with
    | start => omega
    | spend _ ih => omega
    | change _ ih => omega
  omega

/-!
# On paper
Give the jar the value $V = 11a + b$, for $a$ gold and $b$ silver coins. Removing a silver coin lowers $V$ by $1$; swapping a gold coin for ten silver coins changes $V$ by $-11 + 10 = -1$. So after $k$ steps, by induction on $k$, $k + V \le 11a_0 + b_0$. As $V \ge 0$, $k \le 11a_0 + b_0$.
-/
