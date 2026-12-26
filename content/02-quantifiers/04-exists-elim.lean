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
id: quantifiers.exists-elim
title: Using "there exists"
disabled_tactics: tauto
goal_form: intro h
---

# Intro

From $\exists x, P(x)$ you may name an
object $x$ with $P(x)$. You know nothing else about it.

```
obtain ⟨x, hx⟩ := h
```

gives `x` and `hx : P x`. Patterns nest: `obtain ⟨y, hA, hB⟩ := h` for `h : ∃ y, A y ∧ B y`.
-/

variable (α : Type) (P Q R : α → Prop)

/-- If some $x$ satisfies $P(x) \wedge Q(x)$, then some $x$ satisfies $Q(x) \vee R(x)$. -/
theorem quantifiers_exists_elim :
    (∃ x, P x ∧ Q x) → ∃ x, Q x ∨ R x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "An `∃` needs an object. Where could one come from?"
  hint (hidden := true) "Take the object `h` promises, and split its properties."
  hint (hidden := true) "Try `obtain ⟨x, hp, hq⟩ := h`."
  obtain ⟨x, hp, hq⟩ := h
  hint "Which object can you offer as the witness?"
  hint (hidden := true) "Try `use x`."
  use x
  hint "Which side of the `∨` do you have a proof of?"
  hint (hidden := true) "Try `left`, then `exact hq`."
  left
  exact hq

/-!
# Conclusion

The object from `obtain` is new. It need not equal any object you already had. All you know
about it is what `h` said.

# On paper

Assume there is some $x$ with $P(x) \wedge Q(x)$, and fix such an $x$. Then $Q(x)$ holds, so $Q(x) \vee R(x)$ holds. Thus this same $x$ is a witness, and there exists $x$ with $Q(x) \vee R(x)$.
-/
