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
goal_form: intro h
---

# Intro

If *no* $x$ satisfies $P(x)$, then every $x$ fails to. As before, `¬ P x` means
`P x → False`.
-/

variable (α : Type) (P : α → Prop)

/-- If no $x$ satisfies $P(x)$, then $\neg P(x)$ for all $x$. -/
theorem quantifiers_not_exists :
    (¬ ∃ x, P x) → ∀ x, ¬ P x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`¬ P x` is an implication too. What can you introduce?"
  hint (hidden := true) "An arbitrary `x`, then the assumption `P x`."
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "You need `False`. Which hypothesis can produce it?"
  hint (hidden := true) "`h` turns a proof of the `∃` into `False`."
  hint (hidden := true) "Try `apply h`."
  apply h
  hint "The goal is an `∃`. Do you know an object that works?"
  hint (hidden := true) "Try `use x`."
  use x

/-!
# Conclusion

`use x` closed the goal by itself. The remaining goal `P x` was exactly `hx`.

# On paper

Assume there is no $x$ with $P(x)$. Let $x$ be arbitrary; to prove $\neg P(x)$, suppose $P(x)$. Then $x$ is an object satisfying $P$, so there exists $x$ with $P(x)$, contradicting the hypothesis. Hence $\neg P(x)$, and since $x$ was arbitrary, $\forall x, \neg P(x)$.
-/
