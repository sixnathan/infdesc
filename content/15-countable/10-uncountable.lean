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
id: countable.uncountable
title: Too many subsets
new_theorems: exists_surjective_nat Function.cantor_surjective
---

# Intro

A non-empty countable set can be listed: there is a surjection `ℕ → α`.

    exists_surjective_nat α [Nonempty α] [Countable α] : ∃ f : ℕ → α, Function.Surjective f

**Cantor's theorem** says that no function from a set to its power set is surjective:

    Function.cantor_surjective (f : α → Set α) : ¬ Function.Surjective f

Show that `Set ℕ`, the power set of `ℕ`, is **uncountable**. (You will prove Cantor's theorem
yourself in the boss level; for now, use it.)
-/

/-- The power set of $\mathbb{N}$ is uncountable. -/
theorem countable_uncountable : ¬ Countable (Set ℕ) := by
  hint "The goal is a negation. How do you prove `¬ P`?"
  hint (hidden := true) "Assume `Set ℕ` is countable: `intro h`."
  intro h
  hint "A countable set can be listed. Which theorem gives you a listing?"
  hint (hidden := true) "`exists_surjective_nat (Set ℕ)` gives a surjection `ℕ → Set ℕ`. Take it
    apart with `obtain`."
  hint (hidden := true) "Try `obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)`."
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  hint "You have a surjection from `ℕ` onto its own power set. Who objects?"
  hint (hidden := true) "`Function.cantor_surjective f` says `f` is not surjective, but `hf`
    says it is."
  hint (hidden := true) "Try `exact Function.cantor_surjective f hf`."
  exact Function.cantor_surjective f hf

/-!
# Conclusion

There are different sizes of infinity: `ℕ` is countable, but `Set ℕ` is strictly bigger.
-/
