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
id: countable.rationals
title: The rationals
new_theorems: Rat.num_div_den
blocked_theorems: Encodable.countable inferInstance Rat.instEncodable not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

`ℚ` is dense, with infinitely many rationals between any two, and still countable. Every rational
is an integer numerator over a natural-number denominator:

```
Rat.num_div_den q : (q.num : ℚ) / (q.den : ℚ) = q
```

Lean knows that `ℤ × ℕ` is countable.
-/

/-- $\mathbb{Q}$ is countable. -/
theorem countable_rationals : Countable ℚ := by
  hint "Map a countable type onto `ℚ`, as you did for `ℤ`."
  hint (hidden := true) "`(a, b) ↦ a / b` maps `ℤ × ℕ` onto `ℚ`."
  hint (hidden := true) "Try
    `apply Function.Surjective.countable (f := fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)`."
  apply Function.Surjective.countable (f := fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)
  hint (hidden := true) "Take an arbitrary rational. Try `intro q`."
  intro q
  hint "Which pair maps to `q`?"
  hint (hidden := true) "Numerator and denominator. Try `use (q.num, q.den)`."
  use (q.num, q.den)
  hint (hidden := true) "Try `exact Rat.num_div_den q`."
  exact Rat.num_div_den q

/-!
# Conclusion

Many pairs hit the same rational, `1/2 = 2/4`, but a surjection may repeat itself.

# On paper
Since $\mathbb{Z} \times \mathbb{N}$ is countable, it suffices to find a surjection $\mathbb{Z} \times \mathbb{N} \to \mathbb{Q}$. Let $g(p, q) = p/q$ (with $p/0 = 0$, say). Every rational $r$ can be written in lowest terms as $r = p/q$ with $p \in \mathbb{Z}$ and $q \ge 1$; then $g(p, q) = r$. So $g$ is surjective, and $\mathbb{Q}$ is countable.
-/
