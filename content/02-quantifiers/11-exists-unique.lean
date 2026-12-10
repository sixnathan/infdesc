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
id: quantifiers.exists-unique
title: Exactly one
disabled_tactics: tauto
---

# Intro

The book writes `∃! x, P x` for "there is a *unique* `x` such that `P x`". It means two things:

1. *existence*: some `a` satisfies `P a`; and
2. *uniqueness*: any `y` with `P y` is equal to `a`.

Written out, `∃! x, P x` is `∃ x, P x ∧ ∀ y, P y → y = x`, and that is how the statement below
is phrased.

**Strategy (proving unique existence).** Exhibit a witness `a`, show `P a`, then let `y` be
arbitrary with `P y` and prove `y = a`.
-/

variable (α : Type) (P : α → Prop)

/-- If any two objects satisfying $P$ are equal, and $P(a)$ holds, then there is a unique
$x$ satisfying $P(x)$. -/
theorem quantifiers_exists_unique (h : ∀ x y, P x → P y → x = y) (a : α) (ha : P a) :
    ∃ x, P x ∧ ∀ y, P y → y = x := by
  hint "The goal has three parts: a witness, existence and uniqueness. Which can you supply right away?"
  hint (hidden := true) "Provide the witness `a` and the existence part `ha`, leaving uniqueness as a hole with `refine`."
  hint (hidden := true) "Try `refine ⟨a, ha, ?_⟩`."
  refine ⟨a, ha, ?_⟩
  hint "Uniqueness: what does the goal ask you to assume?"
  hint (hidden := true) "Take an arbitrary `y` with `P y`."
  hint (hidden := true) "Try `intro y hy`."
  intro y hy
  hint "Which hypothesis says that two objects satisfying `P` are equal?"
  hint (hidden := true) "Try `exact h y a hy ha`."
  exact h y a hy ha

/-!
# Conclusion

Uniqueness proofs usually look like this: assume a second object with the same property and
show it equals the first.
-/
