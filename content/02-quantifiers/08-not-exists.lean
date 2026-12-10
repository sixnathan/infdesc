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
id: quantifiers.not-exists
title: Nothing exists
disabled_tactics: tauto
blocked_theorems: forall_not_of_not_exists not_exists
---

# Intro

How do negation and quantifiers interact? If there is *no* `x` with `P x`, then every `x`
fails to satisfy `P`.

Remember that `¬ P x` means `P x → False`.
-/

variable (α : Type) (P : α → Prop)

/-- If no $x$ satisfies $P(x)$, then $\neg P(x)$ for all $x$. -/
theorem quantifiers_not_exists (h : ¬ ∃ x, P x) : ∀ x, ¬ P x := by
  hint "The goal is `∀ x, ¬ P x`, and `¬ P x` is an implication. What can you introduce?"
  hint (hidden := true) "Introduce an arbitrary `x`, and then the assumption `P x`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "You need `False`. Which hypothesis can produce it?"
  hint (hidden := true) "`h` turns a proof of `∃ x, P x` into `False`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "The goal is an `∃`. Do you know an object that works?"
  hint (hidden := true) "Try `use x`."
  use x

/-!
# Conclusion

`use x` closed the goal on its own: after choosing `x`, the remaining goal `P x` was exactly
the hypothesis `hx`.
-/
