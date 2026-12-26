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
id: gym-number-theory.divides-n-and-n-plus-two
title: "Two apart"
difficulty: 1
tags: divisibility gcd
needs: division
goal_form: intro h1 h2
---
-/

/-- If $d \mid n$ and $d \mid n + 2$ then $d \mid 2$. In particular $\gcd(n, n+2)$ is $1$ or $2$. -/
theorem gym_nt_divides_two_apart (d n : ℕ) :
    d ∣ n → d ∣ n + 2 → d ∣ 2 := by
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint (hidden := true) "A divisor of $n$ divides $n + 2$ exactly when it divides $2$."
  hint (hidden := true) "Try `exact (Nat.dvd_add_right h1).mp h2`."
  exact (Nat.dvd_add_right h1).mp h2

/-!
# On paper
Since $d \mid n$ and $d \mid n + 2$, $d$ divides the difference $(n + 2) - n = 2$. As $\gcd(n, n+2)$
divides both numbers, it divides $2$, so it is $1$ or $2$.
-/
