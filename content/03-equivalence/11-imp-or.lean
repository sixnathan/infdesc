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
id: equivalence.imp-or
title: Implication as disjunction
disabled_tactics: tauto push
blocked_theorems: imp_iff_not_or Decidable.imp_iff_not_or not_or_of_imp
---

# Intro

An implication `p → q` is false only when `p` is true and `q` is false. So it is equivalent to
`¬p ∨ q`: "either `p` fails, or `q` holds". This equivalence is how the book shows that the
truth table of `→` is forced on us.

Prove it by hand.
-/

variable (p q : Prop)

/-- $p \Rightarrow q$ is logically equivalent to $\neg p \vee q$. -/
theorem equivalence_imp_or : (p → q) ↔ (¬p ∨ q) := by
  hint "How do you prove a biconditional?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Assume `p → q`. Which side of the `∨` can you prove? Does it depend on something?"
    hint (hidden := true) "It depends on whether `p` holds. This direction needs the law of excluded middle."
    hint (hidden := true) "Try `intro h`, then `by_cases hp : p`."
    intro h
    by_cases hp : p
    · hint "If `p` holds, which side of the `∨` can you prove?"
      hint (hidden := true) "Try `right`, then `exact h hp`."
      right
      exact h hp
    · hint "If `p` fails, which side of the `∨` can you prove?"
      hint (hidden := true) "Try `left`, then `exact hp`."
      left
      exact hp
  · hint "What can you assume in this direction? Look at the shape of each assumption."
    hint (hidden := true) "Assume `¬p ∨ q` (splitting into cases) and assume `p`."
    hint (hidden := true) "Try `rintro (hnp | hq) hp`."
    rintro (hnp | hq) hp
    · hint "Do any of your hypotheses clash?"
      hint (hidden := true) "Here `hnp` and `hp` clash."
      hint (hidden := true) "Try `contradiction`."
      contradiction
    · hint "Is the goal one of your hypotheses?"
      hint (hidden := true) "Try `exact hq`."
      exact hq

/-!
# Conclusion

This equivalence is in the library under the name `imp_iff_not_or`.
-/
