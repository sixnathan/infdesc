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
id: division.dvd-combination
title: Linear combinations
new_theorems: dvd_add dvd_sub dvd_refl
disabled_theorems: dvd_add dvd_sub
goal_form: intro hb hc
---

# Intro

A common divisor of `b` and `c` divides every combination `b * x + c * y`. This one fact
drives the Euclidean algorithm, Bézout's lemma and the linear equations at the end of the world.
-/

/-- If $a \mid b$ and $a \mid c$, then $a \mid bx + cy$ for all integers $x, y$. -/
theorem division_dvd_combination (a b c x y : ℤ) :
    a ∣ b → a ∣ c → a ∣ b * x + c * y := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hb hc`."
  intro hb hc
  hint "The pattern from the last level works again."
  hint (hidden := true) "Unpack both hypotheses, then name the multiplier."
  hint (hidden := true) "Try `obtain ⟨k, rfl⟩ := hb` and `obtain ⟨l, rfl⟩ := hc`."
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨l, rfl⟩ := hc
  hint "Write `a * k * x + a * l * y` as `a` times something."
  hint (hidden := true) "Try `use k * x + l * y`, then `ring`."
  use k * x + l * y
  ring

/-!
# Conclusion

With the library's `dvd_add` and `Dvd.dvd.mul_right` this level takes one line:

```
exact dvd_add (hb.mul_right x) (hc.mul_right y)
```

# On paper

Since $a \mid b$ and $a \mid c$, there are integers $k$ and $l$ with $b = ak$ and $c = al$. Then
$$bx + cy = akx + aly = a(kx + ly),$$
and $kx + ly$ is an integer. Hence $a \mid bx + cy$.
-/
