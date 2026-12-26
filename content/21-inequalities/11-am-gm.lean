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
goal_form: intro hx hy
---

# Intro

**AM–GM.** For non-negative reals $x$ and $y$, the *geometric mean* $\sqrt{xy}$ never exceeds the
*arithmetic mean* $\frac{x+y}{2}$.

To avoid square roots, write $x = u^2$ and $y = v^2$. The claim $uv \le \frac{u^2 + v^2}{2}$
then holds for all real $u, v$. `linarith` multiplies out polynomials in its hypotheses, and
this fact from the Numbers world helps:

```
sq_nonneg a : 0 ≤ a ^ 2
```
-/

/-- **AM–GM for two terms.** If $x = u^2$ and $y = v^2$, then $uv \le \frac{x + y}{2}$, which for
$u, v \ge 0$ says $\sqrt{xy} \le \frac{x+y}{2}$. -/
theorem inequalities_am_gm (x y u v : ℝ) :
    x = u ^ 2 → y = v ^ 2 → u * v ≤ (x + y) / 2 := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hx hy`."
  intro hx hy
  hint "Get rid of `x` and `y`."
  hint (hidden := true) "Try `rw [{hx}, {hy}]`."
  rw [hx, hy]
  hint "Which square, expanded, involves `u * v`, `u ^ 2` and `v ^ 2`?"
  hint (hidden := true) "The key fact is `0 ≤ (u - v) ^ 2 = u ^ 2 - 2 * u * v + v ^ 2`."
  hint (hidden := true) "Try `have h := sq_nonneg (u - v)`."
  have h := sq_nonneg (u - v)
  hint "Rearrange."
  hint (hidden := true) "`linarith` expands `(u - v) ^ 2`. Try `linarith`."
  linarith

/-!
# Conclusion

Equality holds exactly when $(u - v)^2 = 0$, that is, when $u = v$.

# On paper
Substituting $x = u^2$ and $y = v^2$, we must show $uv \le \frac{u^2 + v^2}{2}$. Squares are non-negative, so $0 \le (u - v)^2 = u^2 - 2uv + v^2$, that is, $2uv \le u^2 + v^2$. Dividing by $2$ gives the claim.
-/
