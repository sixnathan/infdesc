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
id: propositional.or-elim
title: Proof by cases
new_tactics: rcases
goal_form: intro h
---

# Intro

From $p \vee q$ you don't know which side holds. So
prove the goal twice, once assuming $p$ and once assuming $q$. This is *proof by cases*.

```
rcases hab with ha | hb
```

splits `hab : a ∨ b` into two goals, one with `ha : a` and one with `hb : b`.
-/

/-- Disjunction is symmetric: if $p \vee q$ then $q \vee p$. -/
theorem propositional_or_elim (p q : Prop) :
    p ∨ q → q ∨ p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What can you do with a hypothesis `p ∨ q`?"
  hint (hidden := true) "You don't know which holds. Split into cases."
  hint (hidden := true) "Try `rcases h with hp | hq`."
  rcases h with hp | hq
  · hint "You know `p` here. Which side of the goal is that?"
    hint (hidden := true) "Try `right`, then `exact hp`."
    right
    exact hp
  · hint "You know `q` here. Which side of the goal is that?"
    hint (hidden := true) "Try `left`, then `exact hq`."
    left
    exact hq

/-!
# Conclusion

`rcases` and `obtain` read the same patterns: `⟨hp, hq⟩` for ∧, `hp | hq` for ∨. In fact
`obtain pat := h` is `rcases h with pat`.

# On paper

Suppose $p \vee q$. We do not know which disjunct holds, so we argue by cases. If $p$ holds, then $q \vee p$ holds because its right disjunct is true. If $q$ holds, then $q \vee p$ holds because its left disjunct is true. In either case $q \vee p$.
-/
