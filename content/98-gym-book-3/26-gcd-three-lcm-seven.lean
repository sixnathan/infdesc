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
id: gym-book-3.gcd-three-lcm-seven
title: "gcd 3 and lcm 7"
difficulty: 2
tags: gcd lcm number-theory
needs: division
goal_form: intro hg hl
---
-/

/-- If the greatest common divisor of two integers is $3$ and their least common multiple is $7$, then their product is $21$. (Book, Exercise 7.E.20) -/
theorem book3_gcd_three_lcm_seven (a b : ℤ) :
    Int.gcd a b = 3 → Int.lcm a b = 7 → a * b = 21 := by
  hint (hidden := true) "Try `intro hg hl`."
  intro hg hl
  hint (hidden := true) "The gcd divides $a$, which divides the lcm. So the hypotheses force $3 \\mid 7$: no such integers exist."
  hint (hidden := true) "Chain `Int.gcd_dvd_left a b` with `Int.dvd_lcm_left a b`, then rewrite with `hg` and `hl`."
  hint (hidden := true) "Try `exfalso`."
  exfalso
  have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ (Int.lcm a b : ℤ) :=
    dvd_trans (Int.gcd_dvd_left a b) (Int.dvd_lcm_left a b)
  rw [hg, hl] at h1
  norm_num at h1

/-!
# On paper
For any $a, b$, $\gcd(a, b) \mid a$ and $a \mid \operatorname{lcm}(a, b)$, so $\gcd(a, b) \mid \operatorname{lcm}(a, b)$. Since
$3 \nmid 7$, no integers have gcd $3$ and lcm $7$. The statement's hypothesis is never satisfied, so it is true
vacuously.
-/
