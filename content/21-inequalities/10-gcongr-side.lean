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
goal_form: intro ha hc hab hcd
---

# Intro

**Side goals.** `gcongr` leaves you what it cannot close. Multiplying `a ≤ b` by `c ≤ d` needs
non-negativity conditions, and `gcongr` asks for any it cannot find. Deal with the leftover
goals one at a time.
-/

/-- If $0 \le a \le b$ and $0 \le c \le d$, then $ac \le bd$. -/
theorem inequalities_gcongr_side (a b c d : ℝ) :
    0 ≤ a → 0 ≤ c → a ≤ b → c ≤ d → a * c ≤ b * d := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha hc hab hcd`."
  intro ha hc hab hcd
  hint "Both sides are products of corresponding factors."
  hint (hidden := true) "Try `gcongr`, then look at what remains."
  gcongr
  hint "Which side condition is `gcongr` asking for? Can you derive it?"
  hint (hidden := true) "It needs `0 ≤ b`, which follows from `{ha}` and `{hab}`."
  hint (hidden := true) "Try `linarith`."
  linarith

/-!
# Conclusion

Behind the scenes, $ac \le bc \le bd$. The first step needs $c \ge 0$, the second $b \ge 0$.

# On paper
Since $0 \le a \le b$, also $b \ge 0$. Multiplying $a \le b$ by $c \ge 0$ gives $ac \le bc$, and multiplying $c \le d$ by $b \ge 0$ gives $bc \le bd$. Hence $ac \le bd$.
-/
