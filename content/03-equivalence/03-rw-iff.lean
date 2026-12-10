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
---

# Intro

Equivalent statements are interchangeable. If `h : s ↔ t`, then

```
rw [h]
```

*rewrites* the goal, replacing every `s` in it by `t`. To rewrite a hypothesis `h2` instead,
write `rw [h] at h2`.

After rewriting, `rw` tries to close the goal if it has become something like `t ↔ t`.
-/

variable (p q r : Prop)

/-- If $p \Leftrightarrow q$ and $q \wedge r$, then $p \wedge r$. -/
theorem equivalence_rw_iff (h : p ↔ q) (hqr : q ∧ r) : p ∧ r := by
  hint "The goal mentions `p`, but `hqr` is about `q`. How could `h` help?"
  hint (hidden := true) "Replace `p` by `q` in the goal."
  hint (hidden := true) "Try `rw [h]`."
  rw [h]
  hint "Is the goal now one of your hypotheses?"
  hint (hidden := true) "Try `exact hqr`."
  exact hqr

/-!
# Conclusion

Here `rw` saved you from taking `hqr` apart and reassembling it. Rewriting really pays off
when the statement being replaced is buried deep inside a large formula.
-/
