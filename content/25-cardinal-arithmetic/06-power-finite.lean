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
id: cardinal-arithmetic.power-finite
title: Exponentiation
disabled_tactics: simp norm_num ring
new_theorems: Cardinal.power_def
---

# Intro

Powers count functions:

```
Cardinal.power_def α β : #α ^ #β = #(β → α)
```

Mind the order: functions *from* `β` *to* `α` give `#α ^ #β`. Each of the `|β|` inputs has `|α|`
possible outputs.
-/

open Cardinal

/-- There are $2^3 = 8$ functions $[3] \to [2]$. -/
theorem cardinal_arithmetic_power_finite : #(Fin 3 → Fin 2) = 8 := by
  hint "Same plan as before, with `Cardinal.power_def`."
  hint (hidden := true) "Try `rw [← Cardinal.power_def, Cardinal.mk_fin, Cardinal.mk_fin]`, then `norm_cast`."
  rw [← Cardinal.power_def, Cardinal.mk_fin, Cardinal.mk_fin]
  norm_cast

/-!
# Conclusion

`ℕ` embeds in the cardinals respecting `+`, `·` and powers.

# On paper
By the definition of cardinal exponentiation, the set of functions $[3] \to [2]$ has cardinality $|[2]|^{|[3]|} = 2^3$, and on finite sets this agrees with the power of natural numbers, so it is $8$. Directly: a function $[3] \to [2]$ is determined by choosing one of $2$ values at each of the $3$ inputs, independently, so by the multiplication principle there are $2 \cdot 2 \cdot 2 = 8$ of them.
-/
