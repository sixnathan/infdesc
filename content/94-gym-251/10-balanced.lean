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
id: gym-251.balanced
title: Balanced parentheses
difficulty: 2
tags: strings inductive-sets invariants
needs: inductive-sets
goal_form: intro h
---
-/

/-- Balanced strings, writing `true` for `(` and `false` for `)`. -/
inductive Bal : List Bool → Prop
  | nil : Bal []
  | wrap {w : List Bool} : Bal w → Bal (true :: (w ++ [false]))
  | cat {u v : List Bool} : Bal u → Bal v → Bal (u ++ v)

/-- `+1` for each `(`, `-1` for each `)`. -/
def weight : List Bool → ℤ
  | [] => 0
  | b :: bs => (if b then 1 else -1) + weight bs

/-- Balanced strings of brackets: $\varepsilon$ is balanced; if $w$ is, so is $(w)$; if $u$ and $v$ are, so is $uv$. Counting $($ as $+1$ and $)$ as $-1$, every balanced string has total weight $0$. -/
theorem gym_251_balanced (w : List Bool) :
    Bal w → weight w = 0 := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "First prove that weight is additive, `weight (u ++ v) = weight u + weight v` (induction on `u`), then induct on `h`."
  hint (hidden := true) "With that, each case is a rewrite: `weight (true :: (w ++ [false])) = 1 + weight w + weight [false]`."
  hint (hidden := true) "Try `have hadd : ∀ u v : List Bool, weight (u ++ v) = weight u + weight v := by`."
  have hadd : ∀ u v : List Bool, weight (u ++ v) = weight u + weight v := by
    intro u v
    induction u with
    | nil =>
      rw [List.nil_append, weight]
      ring
    | cons b bs ih =>
      rw [List.cons_append, weight, weight, ih]
      ring
  induction h with
  | nil => rfl
  | wrap _ ih =>
    rw [weight, hadd, ih]
    rfl
  | cat _ _ ihu ihv =>
    rw [hadd, ihu, ihv]
    rfl

/-!
# On paper
First, weight is additive: $\mathrm{wt}(uv) = \mathrm{wt}(u) + \mathrm{wt}(v)$, by induction on $u$, since the weight is a sum over the symbols. Now induct on the rules. $\mathrm{wt}(\varepsilon) = 0$. If $\mathrm{wt}(w) = 0$ then $\mathrm{wt}((w)) = 1 + 0 - 1 = 0$. If $\mathrm{wt}(u) = \mathrm{wt}(v) = 0$ then $\mathrm{wt}(uv) = 0 + 0 = 0$.
-/
