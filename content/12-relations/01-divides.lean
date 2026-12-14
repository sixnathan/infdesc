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

*Divisibility* on `ℤ`: `a ∣ b` means `b = a * k` for some integer `k`. It is a relation,
`fun a b : ℤ => a ∣ b`. To prove `a ∣ b`, name `k` with `use`.

Type `\mid` for ∣.
-/

/-- $3$ divides $12$. -/
theorem relations_divides : (3 : ℤ) ∣ 12 := by
  hint "Which multiplier `k` has `12 = 3 * k`?"
  hint (hidden := true) "Provide it with `use`."
  hint (hidden := true) "Try `use 4`."
  use 4
  hint "Only a numerical fact is left."
  hint (hidden := true) "`norm_num` checks numerical facts. Try `norm_num`."
  norm_num

/-!
# Conclusion

To use `h : a ∣ b` instead, `obtain ⟨k, hk⟩ := h` gives `hk : b = a * k`.

# On paper
Since $12 = 3 \cdot 4$ with $4 \in \mathbb{Z}$, we have $3 \mid 12$.
-/
