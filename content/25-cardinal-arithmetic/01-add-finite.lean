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
id: cardinal-arithmetic.add-finite
title: Adding cardinals
disabled_tactics: simp norm_num ring
new_theorems: Cardinal.add_def Cardinal.mk_fin
---

# Intro

The sum of two cardinals is the size of a disjoint union, and `Fin n` has `n` elements:

```
Cardinal.add_def α β : #α + #β = #(α ⊕ β)
Cardinal.mk_fin n : #(Fin n) = n
```

`norm_cast` moves an equation between casts, such as `(↑4 : Cardinal) = ↑1 + ↑3`, back into `ℕ`
and closes it there if it can.

Type `\oplus` for ⊕.
-/

open Cardinal

/-- $|[2] \sqcup [3]| = 5$. -/
theorem cardinal_arithmetic_add_finite : #(Fin 2 ⊕ Fin 3) = 5 := by
  hint "Turn the disjoint union into a sum of cardinals."
  hint (hidden := true) "Use `Cardinal.add_def` backwards."
  hint (hidden := true) "Try `rw [← Cardinal.add_def]`."
  rw [← Cardinal.add_def]
  hint "Now compute `#(Fin 2)` and `#(Fin 3)`."
  hint (hidden := true) "Try `rw [Cardinal.mk_fin, Cardinal.mk_fin]`."
  rw [Cardinal.mk_fin, Cardinal.mk_fin]
  hint (hidden := true) "Move `↑2 + ↑3 = 5` into `ℕ`. Try `norm_cast`."
  norm_cast

/-!
# Conclusion

The natural numbers sit inside the cardinals, and cardinal addition extends theirs.

# On paper
By the definition of cardinal addition, $|[2] ⊔ [3]| = |[2]| + |[3]| = 2 + 3$, and on finite sets cardinal addition agrees with addition of natural numbers, so this is $5$. Concretely, sending $i$ in the copy of $[2]$ to $i$ and $j$ in the copy of $[3]$ to $2 + j$ is a bijection $[2] ⊔ [3] \to [5]$: the first copy fills $\{1, 2\}$ and the second fills $\{3, 4, 5\}$.
-/
