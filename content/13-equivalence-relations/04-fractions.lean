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
id: equivalence-relations.fractions
title: Fractions
new_theorems: mul_left_cancel₀
goal_form: intro hd h1 h2
---

# Intro

Fractions `a/b` and `c/d` are equal when `a * d = b * c`. Of the three properties, only
transitivity needs a nonzero denominator. New in your inventory, cancelling a nonzero factor:

```
mul_left_cancel₀ : k ≠ 0 → k * x = k * y → x = y
```
-/

/-- If $a/b = c/d$ and $c/d = e/f$ with $d \neq 0$, then $a/b = e/f$, in cross-multiplied form. -/
theorem eqrel_fractions (a b c d e f : ℤ) :
    d ≠ 0 → a * d = b * c → c * f = d * e → a * f = b * e := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hd h1 h2`."
  intro hd h1 h2
  hint "Where can `hd : d ≠ 0` come in?"
  hint (hidden := true) "Multiply both sides of the goal by `d`."
  hint (hidden := true) "Try `apply mul_left_cancel₀ hd`."
  apply mul_left_cancel₀ hd
  hint "Chain equalities that use `h1`, then `h2`."
  hint (hidden := true) "Go via `(a * d) * f` and `b * (c * f)` in a `calc`."
  hint (hidden := true) "Try:

```
calc d * (a * f) = (a * d) * f := by ring
  _ = b * (c * f) := by rw [h1]; ring
  _ = d * (b * e) := by rw [h2]; ring
```"
  calc d * (a * f) = (a * d) * f := by ring
    _ = b * (c * f) := by rw [h1]; ring
    _ = d * (b * e) := by rw [h2]; ring

/-!
# Conclusion

This is how `ℚ` can be built: pairs `(a, b)` with `b ≠ 0`, cut into classes by this relation.

# On paper
Since $d \ne 0$, it suffices to prove $d(af) = d(be)$ and cancel $d$. Using $ad = bc$ and then $cf = de$,
$$d(af) = (ad)f = (bc)f = b(cf) = b(de) = d(be).$$
Cancelling the nonzero factor $d$ gives $af = be$.
-/
