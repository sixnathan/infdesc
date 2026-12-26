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
id: gym-number-theory.dvd-combination
title: "A common divisor divides combinations"
difficulty: 1
tags: divisibility
needs: division
goal_form: intro ha hb
---
-/

/-- If $d \mid a$ and $d \mid b$ then $d \mid 3a - 5b$ (in $\mathbb{Z}$). -/
theorem gym_nt_dvd_combination (d a b : ℤ) :
    d ∣ a → d ∣ b → d ∣ 3 * a - 5 * b := by
  hint (hidden := true) "Try `intro ha hb`."
  intro ha hb
  hint (hidden := true) "Write $a = dk$ and $b = dl$; then $3a - 5b$ is $d$ times something."
  hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := ha`."
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  use 3 * k - 5 * l
  ring

/-!
# On paper
Write $a = dk$ and $b = dl$ with $k, l \in \mathbb{Z}$. Then $3a - 5b = 3dk - 5dl = d(3k - 5l)$, and
$3k - 5l$ is an integer, so $d \mid 3a - 5b$.
-/
