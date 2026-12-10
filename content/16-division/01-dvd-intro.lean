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
id: division.dvd-intro
title: What "divides" means
disabled_tactics: decide norm_num omega simp
---

# Intro

For integers `a` and `b`, we say **`a` divides `b`**, written `a ∣ b`, when `b` is a whole
multiple of `a`: there is an integer `k` with `b = a * k`.

So a statement `a ∣ b` is really an existence statement in disguise.

The bar `∣` is not the keyboard's `|`. Type it as `\mid` or `\|`.
-/

/-- $6$ divides $42$. -/
theorem division_dvd_intro : (6 : ℤ) ∣ 42 := by
  hint "`6 ∣ 42` is an existence statement. How do you prove one of those?"
  hint (hidden := true) "Name a witness `k` with `42 = 6 * k` using `use`. Which `k` works?"
  hint (hidden := true) "Type `use 7`."
  use 7
  hint "What is left is an arithmetic fact. Both sides compute to the same number."
  hint (hidden := true) "Try `rfl`."
  rfl

/-!
# Conclusion

`use` filled in the witness, and `rfl` checked the arithmetic by computing both sides.

Remember the shape: `a ∣ b` unfolds to `∃ k, b = a * k`. Proving it means `use`; using it
means `obtain ⟨k, hk⟩ := h`.
-/
