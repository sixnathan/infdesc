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
id: division.coprime-succ
title: Neighbours are coprime
new_definitions: Nat.Coprime
new_theorems: Nat.dvd_one
disabled_tactics: decide omega simp norm_num
blocked_theorems: Nat.coprime_self_add_right Nat.coprime_add_self_right
---

# Intro

Two numbers are **coprime** when their gcd is `1`: they share no common factor except `1`.
In Lean, `Nat.Coprime a b` is defined to mean `Nat.gcd a b = 1`, and `unfold Nat.Coprime`
reveals that.

Show that consecutive numbers are always coprime. A new fact about `1`:

    Nat.dvd_one : n ∣ 1 ↔ n = 1
-/

/-- For every $n$, $n$ and $n + 1$ are coprime. -/
theorem division_coprime_succ (n : ℕ) : Nat.Coprime n (n + 1) := by
  hint "What does `Nat.Coprime` mean?"
  hint (hidden := true) "Try `unfold Nat.Coprime` to see what you must prove."
  unfold Nat.Coprime
  hint "Facts about the gcd are about divisibility. Can you turn `_ = 1` into a divisibility
    goal?"
  hint (hidden := true) "It is enough to show `Nat.gcd n (n + 1) ∣ 1`, by `Nat.dvd_one`."
  hint (hidden := true) "Try `apply Nat.dvd_one.mp`."
  apply Nat.dvd_one.mp
  hint "Anything dividing both `n` and `n + 1` divides their difference."
  hint (hidden := true) "The gcd divides `n` and `n + 1`. Use `Nat.dvd_add_right` to cancel the
    `n`."
  hint (hidden := true) "`exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n + 1))).mp (Nat.gcd_dvd_right n (n + 1))`."
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left n (n + 1))).mp (Nat.gcd_dvd_right n (n + 1))

/-!
# Conclusion

The same argument shows that any common divisor of `a` and `b` divides `a - b`, a fact used
over and over in number theory.
-/
