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
id: peano.succ-inj
title: Successors determine their predecessors
new_theorems: Nat.succ.inj
disabled_tactics: omega decide norm_num linarith nlinarith positivity simp
goal_form: intro h
---

# Intro

The fourth Peano axiom: the successor function is *injective*. Equal successors come from
equal numbers.

```
Nat.succ.inj : m + 1 = n + 1 → m = n
```
-/

/-- If $m + 1 = n + 1$ then $m = n$. -/
theorem peano_succ_inj (m n : ℕ) :
    m + 1 = n + 1 → m = n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "`h` equates two successors. Which axiom is about those?"
  hint (hidden := true) "Feed `h` to `Nat.succ.inj`."
  hint (hidden := true) "Try `exact Nat.succ.inj h`."
  exact Nat.succ.inj h

/-!
# Conclusion

Injectivity rules out shortcuts, such as two different numbers whose successors are both `5`. No two chains of successors ever merge.

# On paper

The hypothesis says that $m$ and $n$ have the same successor. By Peano's axioms the successor function is injective, so $m = n$.
-/
