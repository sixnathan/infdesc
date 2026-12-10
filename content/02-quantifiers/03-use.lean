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
id: quantifiers.use
title: There exists
new_tactics: use
new_definitions: Exists
disabled_tactics: tauto
---

# Intro

**Strategy (proving an existential statement).** To prove `∃ x, P x`, find a specific object
`a` (the *witness*) and prove `P a`.

In Lean, `use a` proposes `a` as the witness and changes the goal to `P a`. If that remaining
goal is obvious (for instance a hypothesis says exactly it), `use` closes it for you.

Type `∃` as `\exists` or `\ex`.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ satisfies $P(x)$, and there is some object $a$, then some $x$ satisfies
$P(x) \vee Q(x)$. -/
theorem quantifiers_use (h : ∀ x, P x) (a : α) : ∃ x, P x ∨ Q x := by
  hint "Which object can you offer as the witness?"
  hint (hidden := true) "Try `use a`."
  use a
  hint "Now prove `P a ∨ Q a` for the specific `a` you chose. Which side can you prove?"
  hint (hidden := true) "`h` gives `P` for every object, so go left."
  hint (hidden := true) "Try `left`."
  left
  hint "`h` holds for every object, including `a`."
  hint (hidden := true) "Try `exact h a`."
  exact h a

/-!
# Conclusion

Notice the hypothesis `a : α`. Without some object to offer, you could not prove an
existential statement at all: the type `α` might be empty.
-/
