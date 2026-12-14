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
id: gym-book-3.divide-out-gcd
title: "Dividing out the gcd"
difficulty: 1
tags: number-theory gcd
---
-/

/-- Let $a, b \in \mathbb{Z}$, not both zero, and $d = \gcd(a, b)$. Then $\frac{a}{d}$ and $\frac{b}{d}$ are coprime. (Book, Exercise 7.1.33) -/
theorem book3_divide_out_gcd (a b : ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    Int.gcd (a / Int.gcd a b) (b / Int.gcd a b) = 1 := by
  hint (hidden := true) "Write $a = da'$, $b = db'$. Bézout gives $d = au + bv = d(a'u + b'v)$, and $d \\ne 0$, so $a'u + b'v = 1$."
  hint (hidden := true) "Mathlib has the statement as `Int.gcd_div_gcd_div_gcd`; it needs `0 < Int.gcd a b`, which `Int.gcd_pos_iff` reduces to `a ≠ 0 ∨ b ≠ 0`."
  hint (hidden := true) "Try `apply Int.gcd_div_gcd_div_gcd`."
  apply Int.gcd_div_gcd_div_gcd
  rw [Int.gcd_pos_iff]
  tauto

/-!
# On paper
Since $a, b$ are not both zero, $d > 0$. Write $a = da'$ and $b = db'$. By Bézout's lemma there are
$u, v$ with $d = au + bv = d(a'u + b'v)$; cancelling $d \neq 0$ gives $a'u + b'v = 1$. Any common divisor
of $a'$ and $b'$ divides $a'u + b'v = 1$, so $\gcd(a', b') = 1$.
-/
