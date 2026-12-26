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
goal_form: intro h a ha
---

# Intro

**Definition.** "There is a *unique* $x$ with $P(x)$", written $\exists! x,\ P(x)$, means there is
at least one such $x$ and at most one:
$$\exists x,\ (P(x) \wedge \forall y,\ P(y) \Rightarrow y = x)$$
The first half is existence; the second says any $y$ with $P(y)$ is that same $x$. For example,
exactly one real $x$ has $2x = 6$, but $x^2 = 4$ has two solutions, $2$ and $-2$. In Lean:

```
∃ x, P x ∧ ∀ y, P y → y = x
```

Exhibit a witness $a$ and show $P(a)$. Then let $y$
be arbitrary with $P(y)$ and prove $y = a$.
-/

variable (α : Type) (P : α → Prop)

/-- If any two objects satisfying $P$ are equal, and $P(a)$ holds, then there is a unique
$x$ satisfying $P(x)$. -/
theorem quantifiers_exists_unique :
    (∀ x y, P x → P y → x = y) → ∀ a : α, P a → ∃ x, P x ∧ ∀ y, P y → y = x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h a ha`."
  intro h a ha
  hint "Witness, existence, uniqueness. Which can you supply right away?"
  hint (hidden := true) "Supply `a` and `ha`, and leave uniqueness as a hole."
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

Most uniqueness proofs look like this. Take a second object with the same property and show it
equals the first.

# On paper

Assume that any two objects satisfying $P$ are equal, and that $P(a)$.

Existence: $a$ satisfies $P$.

Uniqueness: let $y$ be arbitrary with $P(y)$. Since $P(y)$ and $P(a)$, the hypothesis gives $y = a$.

Hence $a$ is the unique $x$ with $P(x)$.
-/
