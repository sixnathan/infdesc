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
id: propositional.have
title: Intermediate steps
new_tactics: have
goal_form: intro hp hpq hqr
---

# Intro

A written proof often establishes a fact first and uses it later.

```
have hb : b := hab ha
```

adds `hb : b`, proved by the term after `:=`. Here `hab ha` applies `hab : a → b` to `ha : a`.
This is *modus ponens*, the strategy for using an implication.

> Without `:= …`, Lean asks you to prove `b` first, then continues with `hb`.
-/

/-- If $p$, $p \Rightarrow q$ and $q \Rightarrow r$ all hold, then $q \wedge r$ holds. -/
theorem propositional_have (p q r : Prop) :
    p → (p → q) → (q → r) → q ∧ r := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hp hpq hqr`."
  intro hp hpq hqr
  hint "Both halves of the goal need `q`. Could you establish it first?"
  hint (hidden := true) "Add `q` as a hypothesis. Which hypotheses give it?"
  hint (hidden := true) "Try `have hq : q := hpq hp`."
  have hq : q := hpq hp
  hint "What is the shape of the goal?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · exact hq
  · hint "Which hypothesis concludes `r`?"
    hint (hidden := true) "Apply `hqr` to `hq`."
    hint (hidden := true) "Try `exact hqr hq`."
    exact hqr hq

/-!
# Conclusion

If `h : p → q` and `hp : p`, then `h hp : q`. An implication works like a function: a proof
goes in, a proof comes out.

# On paper

From $p$ and $p \Rightarrow q$ we obtain $q$ by modus ponens. From $q$ and $q \Rightarrow r$ we obtain $r$ in the same way. Since $q$ and $r$ both hold, so does $q \wedge r$.
-/
