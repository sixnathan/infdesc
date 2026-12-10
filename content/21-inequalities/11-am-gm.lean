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
id: inequalities.am-gm
title: Arithmetic and geometric means
disabled_tactics: nlinarith positivity
---

# Intro

For non-negative reals `x` and `y`, the **geometric mean** $\sqrt{xy}$ never exceeds the
**arithmetic mean** $\frac{x+y}{2}$. This is the two-term AM–GM inequality.

To stay away from square roots, write $x = u^2$ and $y = v^2$ with $u, v \ge 0$, so that
$\sqrt{xy} = uv$. The claim becomes $uv \le \frac{u^2 + v^2}{2}$. In fact this holds for *all*
real `u` and `v`, so the Lean statement does not even need $u, v \ge 0$; those conditions only
matter for reading $uv$ as $\sqrt{xy}$.

Remember `sq_nonneg a : 0 ≤ a ^ 2` from the Numbers world. Also useful: `linarith` multiplies
out the polynomial expressions in its hypotheses before combining them.
-/

/-- **AM–GM for two terms.** If $x = u^2$ and $y = v^2$, then $uv \le \frac{x + y}{2}$.
For $u, v \ge 0$ this says $\sqrt{xy} \le \frac{x+y}{2}$. -/
theorem inequalities_am_gm (x y u v : ℝ) (hx : x = u ^ 2) (hy : y = v ^ 2) :
    u * v ≤ (x + y) / 2 := by
  hint "Get rid of `x` and `y`."
  hint (hidden := true) "Replace them by the squares: `rw [{hx}, {hy}]`."
  rw [hx, hy]
  hint "Squares are never negative. Which square, expanded, involves `u * v`, `u ^ 2` and `v ^ 2`?"
  hint (hidden := true) "The key fact is `0 ≤ (u - v) ^ 2 = u ^ 2 - 2 * u * v + v ^ 2`."
  hint (hidden := true) "Try `have h := sq_nonneg (u - v)`."
  have h := sq_nonneg (u - v)
  hint "Rearrange."
  hint (hidden := true) "`linarith` expands `(u - v) ^ 2` and finishes."
  linarith

/-!
# Conclusion

Equality holds exactly when $(u - v)^2 = 0$, that is when $x = y$. The inequality of means
generalises to $n$ terms, and is a favourite tool in competition mathematics.
-/
