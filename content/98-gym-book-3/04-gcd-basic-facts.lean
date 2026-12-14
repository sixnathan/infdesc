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
id: gym-book-3.gcd-basic-facts
title: "Three facts about gcds"
difficulty: 1
tags: number-theory gcd
---
-/

/-- For all $a, b \in \mathbb{Z}$: (a) $\gcd(a, b) = \gcd(|a|, |b|)$; (b) $\gcd(a, b) = \gcd(b, a)$; (c) $\gcd(a, 0) = |a|$. (Book, Exercise 7.1.20) -/
theorem book3_gcd_basic_facts (a b : ℤ) :
    Int.gcd a b = Int.gcd |a| |b| ∧ Int.gcd a b = Int.gcd b a ∧ (Int.gcd a 0 : ℤ) = |a| := by
  hint (hidden := true) "A number and its negative have the same divisors, the definition of gcd is symmetric in $a$ and $b$, and every integer divides $0$."
  hint (hidden := true) "In Lean `Int.gcd a b` is the gcd of the absolute values `a.natAbs` and `b.natAbs`; `Int.natAbs_abs` and `Int.gcd_comm` help, and `simp` knows `Int.gcd a 0`."
  hint (hidden := true) "Try `refine ⟨?_, Int.gcd_comm a b, ?_⟩`."
  refine ⟨?_, Int.gcd_comm a b, ?_⟩
  · unfold Int.gcd
    rw [Int.natAbs_abs, Int.natAbs_abs]
  · simp

/-!
# On paper
(a) $d \mid a$ iff $d \mid -a$, so $a$ and $|a|$ have the same divisors, likewise $b$ and $|b|$; hence the pairs
$(a, b)$ and $(|a|, |b|)$ have the same common divisors and the same non-negative gcd. (b) The conditions
"$d \mid a$, $d \mid b$, every common divisor divides $d$" are symmetric in $a, b$. (c) $|a|$ divides $a$ and $0$,
and any common divisor of $a$ and $0$ divides $a$, hence $|a|$; and $|a| \geq 0$.
-/
