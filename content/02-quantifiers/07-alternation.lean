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
id: quantifiers.alternation
title: Swapping quantifiers
disabled_tactics: tauto
---

# Intro

A predicate can have more than one variable: `R x y` might say "`x` loves `y`", or
"`x ≤ y`".

As you saw last level, the order of `∀` and `∃` matters. One direction of swapping is always
valid, though: if there is one `x` that is related to every `y`, then every `y` is related to
some `x`.
-/

variable (α β : Type) (R : α → β → Prop)

/-- If some $x$ satisfies $R(x, y)$ for all $y$, then for every $y$ there is an $x$ with
$R(x, y)$. -/
theorem quantifiers_alternation (h : ∃ x, ∀ y, R x y) : ∀ y, ∃ x, R x y := by
  hint "`h` is an existential hypothesis. What can you get out of it?"
  hint (hidden := true) "Name the special `x` that `h` provides."
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := h`."
  obtain ⟨x, hx⟩ := h
  hint "The goal starts with `∀ y`."
  hint (hidden := true) "Try `intro y`."
  intro y
  hint "Which `x` is related to this `y`?"
  hint (hidden := true) "The `x` from `h` is related to every `y`."
  hint (hidden := true) "Try `use x`."
  use x
  hint "What does `hx` say?"
  hint (hidden := true) "Try `exact hx y`."
  exact hx y

/-!
# Conclusion

Would it work to `intro y` first and only then take `h` apart? Yes, here it would, because the
`x` from `h` does not depend on `y`. The converse statement, from `∀ y, ∃ x, R x y` to
`∃ x, ∀ y, R x y`, is false in general: each `y` may need a different `x`.
-/
