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
id: equivalence.rw-lemma
title: Library equivalences
new_theorems: not_or not_not
disabled_tactics: tauto
goal_form: intro h
---

# Intro

Lean's library holds many equivalences, and `rw` works with all of them. Two are now in your
inventory:

```
not_or  : ¬(p ∨ q) ↔ ¬p ∧ ¬q
not_not : ¬¬p ↔ p
```

Lean fills in `p` and `q` when it finds the pattern.
-/

variable (p q : Prop)

/-- If $\neg(p \vee \neg q)$, then $q \wedge \neg p$. -/
theorem equivalence_rw_lemma :
    ¬(p ∨ ¬q) → q ∧ ¬p := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`h` negates an `∨`. Which inventory theorem fits that shape?"
  hint (hidden := true) "Rewrite `h` with `not_or`, then with `not_not`."
  hint (hidden := true) "Try `rw [not_or, not_not] at h`."
  rw [not_or, not_not] at h
  hint "What shape is `h` now?"
  hint (hidden := true) "Take `h` apart and split the goal."
  hint (hidden := true) "Try `obtain ⟨hnp, hq⟩ := h`, then `constructor`."
  obtain ⟨hnp, hq⟩ := h
  constructor
  · exact hq
  · exact hnp

/-!
# Conclusion

Order matters: `not_not` applies only once `not_or` has exposed the `¬¬q`.

# On paper

By De Morgan's law, $\neg(p \vee \neg q)$ is equivalent to $\neg p \wedge \neg\neg q$, and by double negation $\neg\neg q$ is equivalent to $q$. So the hypothesis says $\neg p \wedge q$. Thus $q$ holds and $\neg p$ holds, and therefore $q \wedge \neg p$.
-/
