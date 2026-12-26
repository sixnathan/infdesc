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
id: gym-book-3.exponents-not-modular
title: "Exponents cannot be reduced modulo n"
difficulty: 1
tags: modular number-theory
needs: modular
---
-/

/-- It is false that for every modulus $n$, all $a \in \mathbb{Z}$ and $k, \ell \in \mathbb{N}$: $k \equiv \ell \pmod n$ implies $a^k \equiv a^\ell \pmod n$. (Book, Exercise 7.3.7) -/
theorem book3_exponents_not_modular :
    ¬ ∀ (n a : ℤ) (k l : ℕ), 0 < n → (k : ℤ) ≡ l [ZMOD n] → a ^ k ≡ a ^ l [ZMOD n] := by
  hint (hidden := true) "Find a counterexample: modulo $3$, $0 \\equiv 3$ but $2^0 = 1$ and $2^3 = 8 \\equiv 2$."
  hint (hidden := true) "Specialise the hypothesis to `3 2 0 3`; `decide` checks congruences between numerals."
  hint (hidden := true) "Try `intro h`."
  intro h
  have := h 3 2 0 3 (by norm_num) (by decide)
  exact absurd this (by decide)

/-!
# On paper
Take $n = 3$, $a = 2$, $k = 0$, $\ell = 3$. Then $k \equiv \ell \pmod 3$, but $a^k = 1$ and $a^\ell = 8 \equiv 2 \pmod 3$,
and $1 \not\equiv 2 \pmod 3$. So the implication fails, and the statement is false.
-/
