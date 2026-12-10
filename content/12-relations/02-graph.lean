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
id: relations.graph
title: Functions are relations
blocked_theorems: existsUnique_eq' existsUnique_eq
---

# Intro

Every function `f : X → Y` gives a relation between `X` and `Y`: relate `x` to `y` when
`f x = y`. This is the **graph** of `f`. Seen as a relation, what makes it a function is that
each `x` is related to **exactly one** `y`.

Recall that `∃! y, P y` means "there is a unique `y` with `P y`". You can prove it with
`refine ⟨y₀, h₀, ?_⟩`, giving the witness `y₀` and a proof `h₀ : P y₀`, and leaving the
uniqueness part: every `y` with `P y` equals `y₀`.
-/

/-- The graph of a function relates each input to exactly one output. -/
theorem relations_graph {X Y : Type*} (f : X → Y) (x : X) : ∃! y, f x = y := by
  hint "Which `y` is `x` related to?"
  hint (hidden := true) "The witness is `f x`, and `f x = f x` holds by `rfl`."
  hint (hidden := true) "Try `refine ⟨f x, rfl, ?_⟩`."
  refine ⟨f x, rfl, ?_⟩
  hint "Now show any `y` with `f x = y` is `f x`."
  hint (hidden := true) "Try `intro y hy`."
  intro y hy
  hint "`hy` is the equation you need, the wrong way round."
  hint (hidden := true) "Try `exact hy.symm`."
  exact hy.symm

/-!
# Conclusion

Conversely, a relation in which each `x` has exactly one partner `y` defines a function. In
the book's set-based language, a function *is* such a relation.
-/
