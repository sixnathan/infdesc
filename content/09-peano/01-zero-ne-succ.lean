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
id: peano.zero-ne-succ
title: Zero comes first
new_theorems: Nat.succ_ne_zero
disabled_tactics: omega decide norm_num linarith nlinarith positivity contradiction tauto simp
---

# Intro

The third Peano axiom: `0` is not the successor of any natural number.

```
Nat.succ_ne_zero n : n + 1 ≠ 0
```

Lean sometimes writes `n + 1` as `n.succ`. They mean the same thing.

> `a ≠ b` is shorthand for `a = b → False`.
-/

/-- For every natural number $n$, $0 \neq n + 1$. -/
theorem peano_zero_ne_succ (n : ℕ) : 0 ≠ n + 1 := by
  hint "A `≠` goal is an implication in disguise."
  hint (hidden := true) "Assume `0 = n + 1` and derive `False`."
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Which axiom produces `False` from `h`?"
  hint (hidden := true) "Apply `Nat.succ_ne_zero n` to `h.symm`, which turns `h` around."
  hint (hidden := true) "Try `exact Nat.succ_ne_zero n h.symm`."
  exact Nat.succ_ne_zero n h.symm

/-!
# Conclusion

Because `0` is no successor, the numbers never loop back around the way the hours on a clock do.

# On paper

Suppose for contradiction that $0 = n + 1$. Then $0$ is the successor of $n$. But by Peano's axioms $0$ is not the successor of any natural number, a contradiction. Hence $0 \ne n + 1$.
-/
