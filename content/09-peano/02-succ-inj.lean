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
---

# Intro

The fourth Peano axiom says the successor function is **injective**: different numbers have
different successors. Put the other way, if two successors are equal then so are the numbers
they came from. In Lean:

    Nat.succ.inj : m + 1 = n + 1 → m = n
-/

/-- If $m + 1 = n + 1$ then $m = n$. -/
theorem peano_succ_inj (m n : ℕ) (h : m + 1 = n + 1) : m = n := by
  hint "`h` is an equation between two successors. Which axiom is about those?"
  hint (hidden := true) "Feed `h` to the axiom `Nat.succ.inj`."
  hint (hidden := true) "Try `exact Nat.succ.inj h`."
  exact Nat.succ.inj h

/-!
# Conclusion

Without this axiom there could be a "shortcut", say two different numbers whose successors
are both `5`. Injectivity rules that out, so every chain of successors carries on without
merging into another.
-/
