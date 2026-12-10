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
id: equivalence.push-hyp
title: Pushing negations
new_tactics: push
disabled_tactics: tauto
blocked_theorems: Classical.not_forall not_exists
---

# Intro

The book gives rules for negating any statement by moving `¬` inwards, step by step:

- `¬(p ∧ q)` becomes `p → ¬q` (equivalently `¬p ∨ ¬q`), and `¬(p ∨ q)` becomes `¬p ∧ ¬q`;
- `¬(p → q)` becomes `p ∧ ¬q`, and `¬¬p` becomes `p`;
- `¬ ∀ x, P x` becomes `∃ x, ¬ P x`, and `¬ ∃ x, P x` becomes `∀ x, ¬ P x`.

The tactic `push Not` applies these rules for you until the negations sit right next to the
basic statements. Use `push Not` on the goal, or `push Not at h` on a hypothesis.

(`push` is a general tactic that pushes an operation inwards; `push Not` pushes negation.)
-/

variable (α β : Type) (R : α → β → Prop)

/-- If it is not the case that every $x$ has some $y$ with $R(x, y)$, then some $x$ has
$\neg R(x, y)$ for all $y$. -/
theorem equivalence_push_hyp (h : ¬ ∀ x, ∃ y, R x y) : ∃ x, ∀ y, ¬ R x y := by
  hint "Can you make `h` look more like the goal?"
  hint (hidden := true) "Push the negation in `h` all the way inside."
  hint (hidden := true) "Try `push Not at h`."
  push Not at h
  hint "Compare `h` with the goal."
  hint (hidden := true) "Try `exact h`."
  exact h

/-!
# Conclusion

Each `¬` that passed a quantifier flipped it: `∀` became `∃` and `∃` became `∀`. You proved
both rules by hand in the previous world.
-/
