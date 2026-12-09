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
---

# Intro

The **magnitude** (or absolute value) of a real number is

$$|x| = \begin{cases} x & \text{if } x \ge 0 \\ -x & \text{if } x < 0. \end{cases}$$

Type `|` with the ordinary bar key. Lean does not unfold `|x|` by itself: you tell it which case
you are in, using a library lemma.

* `abs_of_nonneg : 0 ≤ a → |a| = a`
* `abs_of_pos : 0 < a → |a| = a`
* `abs_of_neg : a < 0 → |a| = -a`

The usual workflow is: first prove the sign condition with `have`, then `rw` with the lemma
applied to it.
-/

/-- If $x < 5$ then $|x - 5| = 5 - x$. -/
theorem inequalities_magnitude (x : ℝ) (hx : x < 5) : |x - 5| = 5 - x := by
  hint "Here `x - 5` is negative. Record that as a hypothesis first, e.g.
  `have h : x - 5 < 0 := by linarith`."
  have h : x - 5 < 0 := by linarith
  hint "Now `rw [abs_of_neg {h}]` replaces `|x - 5|` by `-(x - 5)`."
  rw [abs_of_neg h]
  hint (hidden := true) "What is left is pure algebra: `ring`."
  ring

/-!
# Conclusion

Deciding the sign, then rewriting, is the basic move for magnitudes. Most of the time, though,
you will not know the sign, and will work with `|x|` as a whole: that is the next few levels.
-/
