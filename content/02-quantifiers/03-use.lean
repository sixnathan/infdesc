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
goal_form: intro h a
---

# Intro

To prove $\exists x, P(x)$, find a specific
object $b$, the *witness*, and prove $P(b)$.

```
use b
```

proposes `b` and changes the goal to `P b`. If that goal is obvious, `use` closes it too.

Type `\exists` for ∃.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ satisfies $P(x)$, and there is some object $a$, then some $x$ satisfies
$P(x) \vee Q(x)$. -/
theorem quantifiers_use :
    (∀ x, P x) → ∀ a : α, ∃ x, P x ∨ Q x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h a`."
  intro h a
  hint "Which object can you offer as the witness?"
  hint (hidden := true) "Try `use a`."
  use a
  hint "Which side of `P a ∨ Q a` can you prove?"
  hint (hidden := true) "`h` gives `P` for every object, so go left."
  hint (hidden := true) "Try `left`."
  left
  hint "`h` holds for every object, including `a`."
  hint (hidden := true) "Try `exact h a`."
  exact h a

/-!
# Conclusion

The hypothesis `a : α` mattered. With no object to offer, no existential statement can be
proved. The type `α` might be empty.

# On paper

Assume $P(x)$ holds for every $x$, and let $a$ be the given object. We show that $a$ is a witness. By hypothesis $P(a)$ holds, so the disjunction $P(a) \vee Q(a)$ holds. Hence there exists $x$ with $P(x) \vee Q(x)$, namely $x = a$.
-/
