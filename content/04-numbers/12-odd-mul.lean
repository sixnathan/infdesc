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
id: numbers.odd-mul
title: Odd times odd
blocked_theorems: Odd.mul Int.odd_mul
goal_form: intro hm hn
---

# Intro

Everything from the last few levels, combined.
-/

/-- If $m$ and $n$ are odd, then $mn$ is odd. -/
theorem numbers_odd_mul (m n : ℤ) :
    Odd m → Odd n → Odd (m * n) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hm hn`."
  intro hm hn
  hint "Name the integers that make `m` and `n` odd."
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := hm` and `obtain ⟨l, hl⟩ := hn`."
  obtain ⟨k, hk⟩ := hm
  obtain ⟨l, hl⟩ := hn
  hint "Expand `(2k + 1)(2l + 1)` on paper to find the witness."
  hint (hidden := true) "`(2k + 1)(2l + 1) = 2(2kl + k + l) + 1`."
  hint (hidden := true) "Try `use 2 * k * l + k + l`."
  use 2 * k * l + k + l
  hint "Substitute what `m` and `n` are, then check the algebra."
  hint (hidden := true) "Try `rw [hk, hl]`, then `ring`."
  rw [hk, hl]
  ring

/-!
# Conclusion

Finding the witness was the only creative step. `rw` and `ring` checked the rest.

# On paper
Suppose $m$ and $n$ are odd, say $m = 2k + 1$ and $n = 2l + 1$ for integers $k, l$. Then
$$mn = (2k + 1)(2l + 1) = 4kl + 2k + 2l + 1 = 2(2kl + k + l) + 1.$$
Since $2kl + k + l$ is an integer, $mn$ is odd.
-/
