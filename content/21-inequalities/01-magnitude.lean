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
id: inequalities.magnitude
title: Magnitude
new_theorems: abs_of_nonneg abs_of_neg abs_of_pos
goal_form: intro hx
---

# Intro

**Definition.** The *magnitude* (or absolute value) of a real number is

$|x| = x$ if $x \ge 0$, and $|x| = -x$ if $x < 0$.

Lean does not unfold $|x|$ by itself. Pick the case by rewriting with a lemma given a proof of the sign:
`abs_of_nonneg` (`0 ≤ a`) and `abs_of_pos` (`0 < a`) turn `|a|` into `a`, `abs_of_neg` (`a < 0`) into `-a`.

```
rw [lemma hsign]    -- hsign proves the sign
```

Type `|` with the ordinary bar key.
-/

/-- If $x < 5$ then $|x - 5| = 5 - x$. -/
theorem inequalities_magnitude (x : ℝ) :
    x < 5 → |x - 5| = 5 - x := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hx`."
  intro hx
  hint "Which case are you in? Look at the sign of `x - 5`."
  hint (hidden := true) "`x - 5` is negative. Record that first."
  hint (hidden := true) "Try `have h : x - 5 < 0 := by linarith`."
  have h : x - 5 < 0 := by linarith
  hint "Use the lemma for that case to remove the bars."
  hint (hidden := true) "Try `rw [abs_of_neg {h}]`."
  rw [abs_of_neg h]
  hint "What is left has no magnitudes in it."
  hint (hidden := true) "Pure algebra. Try `ring`."
  ring

/-!
# Conclusion

Deciding the sign, then rewriting, is the basic move. When the sign is unknown, you work with
$|x|$ as a whole instead.

# On paper
Since $x < 5$, we have $x - 5 < 0$, so by the definition of magnitude $|x - 5| = -(x - 5) = 5 - x$.
-/
