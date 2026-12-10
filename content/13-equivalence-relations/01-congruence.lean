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
id: equivalence-relations.congruence
title: Congruence mod n
new_definitions: Int.ModEq
new_theorems: Int.modEq_iff_dvd
disabled_tactics: decide omega rfl simp
---

# Intro

Two integers are **congruent modulo `n`** if they leave the same remainder on division by
`n`; equivalently, if `n` divides their difference. For example `7` and `1` are congruent
modulo `3`.

Lean writes `a ≡ b [ZMOD n]` (type `≡` as `\equiv`). It is defined with remainders, and the
theorem

    Int.modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a

turns it into a divisibility statement. `rw` can rewrite with an `↔` just like with an `=`.
-/

/-- $7 \equiv 1 \pmod 3$. -/
theorem eqrel_congruence : (7 : ℤ) ≡ 1 [ZMOD 3] := by
  hint "Translate the congruence into something you know how to prove."
  hint (hidden := true) "Rewrite with `Int.modEq_iff_dvd`."
  hint (hidden := true) "Try `rw [Int.modEq_iff_dvd]`."
  rw [Int.modEq_iff_dvd]
  hint "The goal is `3 ∣ 1 - 7`. Which `k` has `1 - 7 = 3 * k`?"
  hint (hidden := true) "Try `use -2`."
  use -2
  hint "Check the arithmetic."
  hint (hidden := true) "`norm_num` (from the Numbers world) checks it. Try `norm_num`."
  norm_num

/-!
# Conclusion

Congruence mod `n` is our first big example of an equivalence relation. The Modular
Arithmetic world builds a whole theory on it.
-/
