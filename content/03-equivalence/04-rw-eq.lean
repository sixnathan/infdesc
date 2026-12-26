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
id: equivalence.rw-eq
title: Rewriting with equations
disabled_tactics: tauto
goal_form: intro hab hcb ha
---

# Intro

`rw` works with equations too. With `h : s = t`, `rw [h]` replaces every `s` by `t`, always
left to right. To go right to left:

```
rw [← h]
```

`rw [h1, h2]` is `rw [h1]` followed by `rw [h2]`.

Type `\l` for ←.
-/

variable (α : Type) (P : α → Prop)

/-- If $a = b$, $c = b$ and $P(a)$, then $P(c)$. -/
theorem equivalence_rw_eq (a b c : α) :
    a = b → c = b → P a → P c := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hab hcb ha`."
  intro hab hcb ha
  hint "Which equations lead from `c` to `a`?"
  hint (hidden := true) "Rewrite `c` to `b`, then `b` to `a` with `←`."
  hint (hidden := true) "Try `rw [hcb, ← hab]`."
  rw [hcb, ← hab]
  hint "Is the goal now one of your hypotheses?"
  hint (hidden := true) "Try `exact ha`."
  exact ha

/-!
# Conclusion

Rewriting the hypothesis works too: `rw [hab, ← hcb] at ha` turns `ha` into `P c`.

# On paper

From $c = b$ and $a = b$ we get $c = b = a$, so $c = a$. Hence the statement $P(c)$ is the statement $P(a)$, which holds by hypothesis. Therefore $P(c)$.
-/
