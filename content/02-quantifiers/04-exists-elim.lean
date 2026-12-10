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
---

# Intro

**Strategy (assuming an existential statement).** If you know `∃ x, P x`, you may introduce a
name, say `x`, for an object with `P x`. You know nothing else about it.

In Lean, `obtain` does this too: if `h : ∃ x, P x`, then

```
obtain ⟨x, hx⟩ := h
```

gives you an object `x` and a hypothesis `hx : P x`. As before, patterns nest:
`obtain ⟨y, hA, hB⟩ := h` for `h : ∃ y, A y ∧ B y`.
-/

variable (α : Type) (P Q R : α → Prop)

/-- If some $x$ satisfies $P(x) \wedge Q(x)$, then some $x$ satisfies $Q(x) \vee R(x)$. -/
theorem quantifiers_exists_elim (h : ∃ x, P x ∧ Q x) : ∃ x, Q x ∨ R x := by
  hint "To prove an `∃`, you need an object. Where could one come from?"
  hint (hidden := true) "Get your hands on the object that `h` promises, and split its two properties."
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

The object from `obtain` is a *new* name. You must not assume it equals any object you
already had: all you know about it is what `h` said.
-/
