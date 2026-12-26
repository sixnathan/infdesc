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
id: quantifiers.refine
title: Filling in the blanks
new_tactics: refine
disabled_tactics: tauto
goal_form: intro ha h
---

# Intro

The *anonymous constructor* `⟨a, b, c⟩` builds a proof of an `∃` or `∧` from its parts.
`exact` needs every part at once. `refine` accepts holes `?_`, and each hole becomes a new goal.

```
refine ⟨b, ?_, hq⟩
```

gives the witness `b` and the second part `hq`, and leaves the first part to prove.
-/

variable (α : Type) (P Q : α → Prop)

/-- If $P(a)$ holds and $P(x) \Rightarrow Q(x)$ for every $x$, then some $x$ satisfies
$P(x) \wedge Q(x)$. -/
theorem quantifiers_refine (a : α) :
    P a → (∀ x, P x → Q x) → ∃ x, P x ∧ Q x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha h`."
  intro ha h
  hint "Which parts of the goal do you already have?"
  hint (hidden := true) "Give `a` and `ha` now, and leave a hole."
  hint (hidden := true) "Try `refine ⟨a, ha, ?_⟩`."
  refine ⟨a, ha, ?_⟩
  hint "What does `h` say about `a`?"
  hint (hidden := true) "Try `exact h a ha`."
  exact h a ha

/-!
# Conclusion

`constructor` is like `refine ⟨?_, ?_⟩`, and `use a` is like `refine ⟨a, ?_⟩` followed by an
attempt to close the goal.

# On paper

Assume $P(a)$, and $P(x) \Rightarrow Q(x)$ for every $x$. We take $a$ as the witness. We already know $P(a)$. Applying the second hypothesis to $a$ gives $P(a) \Rightarrow Q(a)$, so $Q(a)$ holds by modus ponens. Thus $P(a) \wedge Q(a)$, and there exists $x$ with $P(x) \wedge Q(x)$.
-/
