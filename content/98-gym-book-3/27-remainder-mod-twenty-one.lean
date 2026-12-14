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
id: gym-book-3.remainder-mod-twenty-one
title: "Remainders modulo 21, seen modulo 7"
difficulty: 1
tags: number-theory modular
---
-/

/-- True or false: every integer is congruent modulo $7$ to its remainder when divided by $21$. It is true. (Book, Exercise 7.E.21) -/
theorem book3_remainder_mod_twenty_one (a : ℤ) : a ≡ a % 21 [ZMOD 7] := by
  hint (hidden := true) "$a = 21q + r$ and $7 \\mid 21q$, so $a \\equiv r \\pmod 7$."
  hint (hidden := true) "`Int.emod_emod_of_dvd a (h : 7 ∣ 21) : a % 21 % 7 = a % 7`."
  hint (hidden := true) "Try `unfold Int.ModEq`."
  unfold Int.ModEq
  rw [Int.emod_emod_of_dvd a (by norm_num : (7 : ℤ) ∣ 21)]

/-!
# On paper
Divide $a$ by $21$: $a = 21q + r$ with $0 \leq r < 21$ the remainder. Then $a - r = 21q = 7 \cdot 3q$, so $7 \mid a - r$, which
is exactly $a \equiv r \pmod 7$. The same argument shows that $a$ is congruent modulo $d$ to its remainder modulo $m$
whenever $d \mid m$.
-/
