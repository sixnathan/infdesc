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
---

# Intro

The anonymous constructor `⟨a, b, c⟩` builds proofs of `∃` and `∧` statements from their
parts: for `∃ x, P x ∧ Q x` the parts are a witness, a proof of `P` and a proof of `Q`.

`exact` needs all the parts at once. With `refine`, you can leave holes, written `?_`, and
Lean turns each hole into a new goal:

```
refine ⟨b, ?_, hq⟩
```

provides the witness `b` and the proof `hq` of the second part, and leaves the first part to
prove.
-/

variable (α : Type) (P Q : α → Prop)

/-- If $P(a)$ holds and $P(x) \Rightarrow Q(x)$ for every $x$, then some $x$ satisfies
$P(x) \wedge Q(x)$. -/
theorem quantifiers_refine (a : α) (ha : P a) (h : ∀ x, P x → Q x) : ∃ x, P x ∧ Q x := by
  hint "The goal needs a witness, a proof of `P`, and a proof of `Q`. Which of these do you already have?"
  hint (hidden := true) "Give the witness `a` and the first part `ha` now, and leave a hole for the second."
  hint (hidden := true) "Try `refine ⟨a, ha, ?_⟩`."
  refine ⟨a, ha, ?_⟩
  hint "What does `h` say about `a`?"
  hint (hidden := true) "Try `exact h a ha`."
  exact h a ha

/-!
# Conclusion

`refine` is a general tool: `constructor` is like `refine ⟨?_, ?_⟩`, and `use a` is like
`refine ⟨a, ?_⟩` followed by an attempt to close the goal.
-/
