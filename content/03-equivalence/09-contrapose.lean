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
id: equivalence.contrapose
title: The contrapositive
new_tactics: contrapose!
disabled_tactics: tauto
goal_form: intro h
---

# Intro

To prove `p → q`, assume `¬q` and prove `¬p`. The
*contrapositive* `¬q → ¬p` is logically equivalent to `p → q`.

```
contrapose! hs
```

turns `hs : s` and goal `t` into `hs : ¬t` and goal `¬s`. The `!` then pushes the negations
inside, as `push Not` does.
-/

variable (p q : Prop)

/-- If $\neg q \Rightarrow \neg p$, then $p \Rightarrow q$. -/
theorem equivalence_contrapose :
    (¬q → ¬p) → (p → q) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "The goal is an implication. What may you assume?"
  hint (hidden := true) "Try `intro hp`."
  intro hp
  hint "`h` is about `¬q` and `¬p`. Which new tactic helps?"
  hint (hidden := true) "Swap the roles of `hp` and the goal."
  hint (hidden := true) "Try `contrapose! hp`."
  contrapose! hp
  hint "What does `h` give you from `hp`?"
  hint (hidden := true) "Try `exact h hp`."
  exact h hp

/-!
# Conclusion

Don't confuse the contrapositive `¬q → ¬p` with the *converse* `q → p`, which may well be
false.

# On paper

Assume $\neg q \Rightarrow \neg p$, and suppose $p$; we must show $q$. Suppose for contradiction that $\neg q$. Then the hypothesis gives $\neg p$, which contradicts $p$. Hence $q$, and so $p \Rightarrow q$. In other words, an implication follows from its contrapositive.
-/
