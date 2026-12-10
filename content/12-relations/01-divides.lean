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
id: relations.divides
title: A relation
disabled_tactics: decide omega linarith nlinarith simp positivity
---

# Intro

Our main example in this world is **divisibility** on the integers: `a ∣ b` (type `\mid`)
means `b = a * k` for some integer `k`. It is a relation: for each pair `a, b` it is a
statement, true or false. As a function, it is `fun a b : ℤ => a ∣ b`.

To prove `a ∣ b`, give the `k` with `use`. Let's start with an easy one: `3 ∣ 12`.
-/

/-- $3$ divides $12$. -/
theorem relations_divides : (3 : ℤ) ∣ 12 := by
  hint "Which multiplier `k` has `12 = 3 * k`?"
  hint (hidden := true) "Provide it with `use`."
  hint (hidden := true) "Try `use 4`."
  use 4
  hint "Left to check: `12 = 3 * 4`, a numerical fact."
  hint (hidden := true) "`norm_num` (from the Numbers world) verifies numerical facts like
    this. Try `norm_num`."
  norm_num

/-!
# Conclusion

To prove `a ∣ b`, you name the multiplier and check the arithmetic. Taking apart a hypothesis
`h : a ∣ b` works the other way: `obtain ⟨k, hk⟩ := h` gives `hk : b = a * k`.
-/
