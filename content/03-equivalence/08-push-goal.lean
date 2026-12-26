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
id: equivalence.push-goal
title: Disproving a universal statement
disabled_tactics: tauto
goal_form: intro h a hqa
---

# Intro

To prove `¬ ∀ x, P x`, find a counterexample: an
`x` with `¬ P x`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If $P(x) \Rightarrow Q(x)$ for all $x$ and $Q(a)$ is false, then not every $x$ satisfies
$P(x)$. -/
theorem equivalence_push_goal :
    (∀ x, P x → Q x) → ∀ a : α, ¬ Q a → (¬ ∀ x, P x) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h a hqa`."
  intro h a hqa
  hint "The goal is a negated `∀`. What could it become?"
  hint (hidden := true) "Push the negation in the goal inside."
  hint (hidden := true) "Try `push Not`."
  push Not
  hint "Which object is the counterexample?"
  hint (hidden := true) "Which object do your hypotheses single out?"
  hint (hidden := true) "Try `use a`."
  use a
  hint "The goal is a negation. What may you assume?"
  hint (hidden := true) "Assume `P a`. Then `h a` clashes with `hqa`."
  hint (hidden := true) "Try `intro hpa`, then `exact hqa (h a hpa)`."
  intro hpa
  exact hqa (h a hpa)

/-!
# Conclusion

One example disproves a universal statement. Proving one takes an argument that covers every
case.

# On paper

Assume $P(x) \Rightarrow Q(x)$ for every $x$, and $\neg Q(a)$. To show that not every $x$ satisfies $P(x)$, it suffices to exhibit a counterexample, and we claim $a$ is one: that is, $\neg P(a)$. Suppose $P(a)$. Then the hypothesis applied to $a$ gives $Q(a)$, contradicting $\neg Q(a)$. Hence $\neg P(a)$, so $\neg \forall x, P(x)$.
-/
