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
id: equivalence.rw-iff
title: Rewriting
new_tactics: rw
disabled_tactics: tauto
goal_form: intro h hqr
---

# Intro

Equivalent statements are interchangeable. If `hst : s ↔ t`, then

```
rw [hst]
```

*rewrites* the goal, replacing every `s` by `t`. `rw [hst] at h'` rewrites the hypothesis `h'`
instead. If the goal becomes `t ↔ t`, `rw` closes it.
-/

variable (p q r : Prop)

/-- If $p \Leftrightarrow q$ and $q \wedge r$, then $p \wedge r$. -/
theorem equivalence_rw_iff :
    (p ↔ q) → q ∧ r → p ∧ r := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h hqr`."
  intro h hqr
  hint "The goal has `p`, `hqr` has `q`. How can `h` help?"
  hint (hidden := true) "Replace `p` by `q` in the goal."
  hint (hidden := true) "Try `rw [h]`."
  rw [h]
  hint "Is the goal now one of your hypotheses?"
  hint (hidden := true) "Try `exact hqr`."
  exact hqr

/-!
# Conclusion

`rw` spared you taking `hqr` apart. It pays most when the statement it replaces sits deep
inside a formula.

# On paper

Since $p \Leftrightarrow q$, replacing $p$ by $q$ in a statement gives an equivalent statement. So $p \wedge r$ is equivalent to $q \wedge r$, which holds by hypothesis. Hence $p \wedge r$.
-/
