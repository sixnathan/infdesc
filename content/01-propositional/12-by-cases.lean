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
id: propositional.by-cases
title: The law of excluded middle
new_tactics: by_cases
goal_form: intro h1 h2
---

# Intro

**Law of excluded middle.** For any proposition $p$, either $p$ or $\neg p$ is true. So any
proof may split on $p$.

```
by_cases ha : a
```

gives two goals, one with `ha : a` and one with `ha : ¬a`.
-/

/-- If $q$ follows from $p$ and also from $\neg p$, then $q$ is true. -/
theorem propositional_by_cases (p q : Prop) :
    (p → q) → (¬p → q) → q := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h1 h2`."
  intro h1 h2
  hint "Both hypotheses need something about `p`. What do you know about it?"
  hint (hidden := true) "Split into cases: `p` true or `p` false."
  hint (hidden := true) "Try `by_cases hp : p`."
  by_cases hp : p
  · hint "Which hypothesis applies in this case?"
    hint (hidden := true) "Try `exact h1 hp`."
    exact h1 hp
  · hint "Which hypothesis applies in this case?"
    hint (hidden := true) "Try `exact h2 hp`."
    exact h2 hp

/-!
# Conclusion

`rcases` splits an `∨` you already have. `by_cases` splits on any proposition, with no
hypothesis needed. `t <;> u` runs `u` on every goal that `t` leaves.

# On paper

Assume $p \Rightarrow q$ and $\neg p \Rightarrow q$. By the law of excluded middle, either $p$ or $\neg p$ holds. If $p$, then $q$ follows from the first hypothesis. If $\neg p$, then $q$ follows from the second. In either case $q$.
-/
