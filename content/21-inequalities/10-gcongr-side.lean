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
id: inequalities.gcongr-side
title: Side goals
disabled_tactics: nlinarith
---

# Intro

Sometimes `gcongr` cannot close everything by itself and leaves goals for you. To multiply two
inequalities `a ≤ b` and `c ≤ d` you need non-negativity conditions, and `gcongr` will ask for any
it cannot find. Look at the goals it leaves and deal with them one at a time.
-/

/-- If $0 \le a \le b$ and $0 \le c \le d$, then $ac \le bd$. -/
theorem inequalities_gcongr_side (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b)
    (hcd : c ≤ d) : a * c ≤ b * d := by
  hint "Both sides are products of corresponding factors."
  hint (hidden := true) "Use `gcongr`, then look at what remains."
  gcongr
  hint "Which side condition is `gcongr` asking for? Can you derive it from your hypotheses?"
  hint (hidden := true) "`gcongr` needs `0 ≤ b`, which it could not see directly. It follows
  from `{ha}` and `{hab}`."
  hint (hidden := true) "`linarith`"
  linarith

/-!
# Conclusion

Behind the scenes `gcongr` used the fact that $ac \le bc \le bd$ — and the first step needs
$c \ge 0$, the second $b \ge 0$.
-/
