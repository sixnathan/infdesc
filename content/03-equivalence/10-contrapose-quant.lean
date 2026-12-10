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
id: equivalence.contrapose-quant
title: Contraposition with quantifiers
disabled_tactics: tauto
blocked_theorems: forall_not_of_not_exists not_exists
---

# Intro

Contraposition shines when the negated statements become simpler after pushing negations. The
statement below says: if `h` holds, then `¬q` implies that no `x` satisfies `P`.
-/

variable (α : Type) (P : α → Prop) (q : Prop)

/-- If the existence of an $x$ with $P(x)$ implies $q$, then $\neg q$ implies that $\neg P(x)$
for all $x$. -/
theorem equivalence_contrapose_quant (h : (∃ x, P x) → q) : ¬q → ∀ x, ¬ P x := by
  hint "The goal is an implication. What can you assume?"
  hint (hidden := true) "Try `intro hnq`."
  intro hnq
  hint "Compare `hnq` and the goal with `h`. Would they match better the other way round?"
  hint (hidden := true) "Take the contrapositive, and look at what the new hypothesis and goal become."
  hint (hidden := true) "Try `contrapose! hnq`."
  contrapose! hnq
  hint "Compare the goal with `h`."
  hint (hidden := true) "Try `exact h hnq`."
  exact h hnq

/-!
# Conclusion

`contrapose!` negated the goal `∀ x, ¬ P x` and pushed the negation through, giving
`∃ x, P x`.
-/
