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
id: sets.univ
title: The universal set
new_theorems: Set.mem_univ
new_definitions: Set.univ
---

# Intro

Every set in Lean lives inside a type `α`. The set of *all* elements of `α` is `Set.univ`, and
`Set.mem_univ x` proves `x ∈ Set.univ`.

Plain `simp` (with no `only`) uses a large collection of lemmas tagged by Mathlib as
simplifications, including `Set.mem_univ` and `Set.mem_ofPred_eq`. It is powerful but not
always predictable, so use it to clean up routine steps and then finish by hand.
-/

/-- Every object either has property $P$ or doesn't: $\{x \mid P(x) \vee \neg P(x)\}$ is the universal set. -/
theorem sets_univ {α : Type} (P : α → Prop) : {x | P x ∨ ¬P x} = Set.univ := by
  hint "How do you prove that two sets are equal?"
  hint (hidden := true) "Compare elements with `ext x`."
  ext x
  hint "Both memberships can be unfolded. Which new tactic does routine unfolding for you?"
  hint (hidden := true) "Let the simplifier unfold both memberships: `simp`."
  simp
  hint "What's left is a law of logic. Which one?"
  hint (hidden := true) "It is the law of excluded middle. `tauto` proves it; or use `by_cases h : P x`."
  hint (hidden := true) "Type `tauto`."
  tauto

/-!
# Conclusion

`simp` turned `x ∈ Set.univ` into `True` and unfolded the set-builder membership. Tidying a goal
with `simp` and finishing with logic is a pattern you will use a lot.
-/
