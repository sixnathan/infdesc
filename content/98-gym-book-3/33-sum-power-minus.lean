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
id: gym-book-3.sum-power-minus
title: "p divides (a + b)^p − a − b"
difficulty: 2
tags: number-theory fermat modular
---

# Intro
The story's `fermat_little` is stated for natural $a$; reduce an integer to its remainder first.
-/

/-- Always, sometimes or never: for $a, b \in \mathbb{Z}$ and a positive prime $p$, $p \mid (a + b)^p - a - b$. Always. (Book, Exercise 7.E.30) -/
theorem book3_sum_power_minus (a b : ℤ) (p : ℕ) (hp : p.Prime) : (p : ℤ) ∣ (a + b) ^ p - a - b := by
  hint (hidden := true) "This is Fermat's little theorem for $x = a + b$: $x^p \\equiv x \\pmod p$. For an integer $x$, let $m \\geq 0$ be its remainder; then $x^p \\equiv m^p \\equiv m \\equiv x$."
  hint (hidden := true) "`Int.mod_modEq x p`, `Int.emod_nonneg`, `Int.toNat_of_nonneg`, `Int.ModEq.pow` and `Int.ModEq.dvd`."
  hint (hidden := true) "Try `have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero`."
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : (a + b) % p = (((a + b) % p).toNat : ℤ) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg (a + b) hp0)).symm
  have hm : a + b ≡ (((a + b) % p).toNat : ℤ) [ZMOD p] := by
    rw [← hx]
    exact (Int.mod_modEq (a + b) p).symm
  have h1 : (a + b) ^ p ≡ a + b [ZMOD p] :=
    ((hm.pow p).trans (fermat_little p hp _)).trans hm.symm
  rw [show (a + b) ^ p - a - b = (a + b) ^ p - (a + b) by ring]
  exact Int.ModEq.dvd h1.symm

/-!
# On paper
Let $x = a + b$ and let $m \in \{0, \dots, p - 1\}$ be its remainder modulo $p$, so $x \equiv m$. By Fermat's little
theorem $m^p \equiv m \pmod p$. Hence $x^p \equiv m^p \equiv m \equiv x \pmod p$, i.e. $p \mid x^p - x = (a + b)^p - a - b$.
-/
