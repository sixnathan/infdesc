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
id: peano.predecessor
title: Every nonzero number has a predecessor
disabled_tactics: omega
goal_form: intro h
---

# Intro

A number that is not `0` must be a successor.
-/

/-- If $n \neq 0$, then $n = m + 1$ for some $m$. -/
theorem peano_predecessor (n : ℕ) :
    n ≠ 0 → ∃ m, m + 1 = n := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What can `n` be?"
  hint (hidden := true) "Split `n` with `cases`. One case is impossible."
  hint (hidden := true) "Try `cases n with | zero => ... | succ m => ...`."
  cases n with
  | zero =>
    hint "Look at `h` in this case."
    hint (hidden := true) "`h : 0 ≠ 0` is absurd: apply it to `rfl`."
    hint (hidden := true) "Try `exfalso` and then `exact h rfl`."
    exfalso
    exact h rfl
  | succ m =>
    hint "Here `n` is `m + 1`. What is its predecessor?"
    hint (hidden := true) "Try `use m`."
    use m

/-!
# Conclusion

`m` is the *predecessor* of `n`. Only `0` lacks one.

# On paper

By the previous result, either $n = 0$ or $n = m + 1$ for some natural number $m$. The first case is impossible, since $n \ne 0$ by hypothesis. So $n = m + 1$ for some $m$, as required.
-/
