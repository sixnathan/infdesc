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
id: gym-book-3.no-cancelling
title: "Cancelling a nonzero factor can fail"
difficulty: 1
tags: modular number-theory
needs: modular
---
-/

/-- It is false that for every modulus $n$ and all $a, b, q \in \mathbb{Z}$ with $q \not\equiv 0 \pmod n$: $qa \equiv qb \pmod n$ implies $a \equiv b \pmod n$. (Book, Exercise 7.3.8) -/
theorem book3_no_cancelling :
    ¬ ∀ n a b q : ℤ, 0 < n → ¬ q ≡ 0 [ZMOD n] → q * a ≡ q * b [ZMOD n] → a ≡ b [ZMOD n] := by
  hint (hidden := true) "Modulo $4$: $2 \\cdot 0 \\equiv 2 \\cdot 2$, yet $0 \\not\\equiv 2$, and $2 \\not\\equiv 0$."
  hint (hidden := true) "Specialise to `4 0 2 2`; `decide` checks each congruence between numerals."
  hint (hidden := true) "Try `intro h`."
  intro h
  have := h 4 0 2 2 (by norm_num) (by decide) (by decide)
  exact absurd this (by decide)

/-!
# On paper
Take $n = 4$, $q = 2$, $a = 0$, $b = 2$. Then $q = 2 \not\equiv 0 \pmod 4$ and $qa = 0 \equiv 4 = qb \pmod 4$, but
$a = 0 \not\equiv 2 = b \pmod 4$. So cancellation fails; it is valid when $q$ is coprime to $n$, not merely nonzero.
-/
