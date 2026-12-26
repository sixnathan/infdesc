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
id: quantifiers.forall-intro
title: For all
new_definitions: Forall
disabled_tactics: tauto
goal_form: intro h
---

# Intro

To prove $\forall x, P(x)$, let $x$ be
arbitrary and prove $P(x)$.

```
intro y
```

does this, as for implications, naming the arbitrary object `y`.

If `h : ∀ x, P x`, then `h a : P a` for any
`a` you like.

Type `\forall` for ∀.
-/

variable (α : Type) (P Q : α → Prop)

/-- If every $x$ satisfies both $P(x)$ and $Q(x)$, then every $x$ satisfies $Q(x)$. -/
theorem quantifiers_forall_intro :
    (∀ x, P x ∧ Q x) → ∀ x, Q x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "How do you prove a statement about every `x`?"
  hint (hidden := true) "Start with an arbitrary `x`."
  hint (hidden := true) "Try `intro x`."
  intro x
  hint "What does `h` tell you about this particular `x`?"
  hint (hidden := true) "`h x` proves `P x ∧ Q x`. Split it."
  hint (hidden := true) "Try `obtain ⟨hp, hq⟩ := h x`."
  obtain ⟨hp, hq⟩ := h x
  hint "Does a hypothesis say exactly what the goal says?"
  hint (hidden := true) "Try `exact hq`."
  exact hq

/-!
# Conclusion

`x` is a *bound* variable: `∀ x, Q x` and `∀ y, Q y` say the same thing. So the name after
`intro` is yours.

# On paper

Assume that $P(x) \wedge Q(x)$ holds for every $x$. Let $x$ be arbitrary. Applying the hypothesis to this $x$ gives $P(x) \wedge Q(x)$, and in particular $Q(x)$. Since $x$ was arbitrary, $Q(x)$ holds for all $x$.
-/
