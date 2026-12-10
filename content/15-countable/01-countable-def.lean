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
id: countable.countable-def
title: What countable means
new_definitions: Countable
new_theorems: countable_iff_exists_injective
disabled_tactics: tauto
---

# Intro

A type `α` is **countable** if we can give every element its own natural-number label, with no
label used twice. That is, there is an injection `α → ℕ`. Lean writes `Countable α`, and the
theorem

    countable_iff_exists_injective α : Countable α ↔ ∃ f : α → ℕ, Function.Injective f

unfolds it. (Finite sets are countable too: "countable" means "finite or listable".)
-/

/-- If $\alpha$ injects into $\mathbb{N}$, then $\alpha$ is countable. -/
theorem countable_countable_def {α : Type} (f : α → ℕ) (hf : Function.Injective f) :
    Countable α := by
  hint "`Countable α` is hard to work with directly. Is there a theorem that says what it means?"
  hint (hidden := true) "`countable_iff_exists_injective` turns the goal into an `∃`. Rewrite with it."
  hint (hidden := true) "Try `rw [countable_iff_exists_injective]`."
  rw [countable_iff_exists_injective]
  hint "You need an injective function `α → ℕ`. Look at your hypotheses."
  hint (hidden := true) "Try `use f`."
  use f

/-!
# Conclusion

`use f` supplied the function and then noticed that `hf` proves the rest.
-/
