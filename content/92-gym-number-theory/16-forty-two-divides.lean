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
id: gym-number-theory.forty-two-divides
title: "Forty-two"
difficulty: 3
tags: fermat modular
needs: modular finite-sets
---
-/

/-- For every $n \in \mathbb{N}$, $42 \mid n^7 - n$. -/
theorem gym_nt_forty_two_divides (n : ℕ) : (42 : ℤ) ∣ (n : ℤ) ^ 7 - n := by
  hint (hidden := true) "$42 = 2 \\cdot 3 \\cdot 7$. Fermat gives $n^7 \\equiv n \\pmod 7$ directly; for $3$ and $2$, reduce $n^7$ using $n^3 \\equiv n$ and $n^2 \\equiv n$. Pairwise coprime divisors combine."
  hint (hidden := true) "`fermat_little 7 (by decide) n`, with `exact_mod_cast` to tidy `↑7`; `Int.ModEq.dvd` turns `a ≡ b` into `n ∣ b - a`; `omega` combines `2 ∣ X`, `3 ∣ X`, `7 ∣ X`."
  hint (hidden := true) "Try `have h7 : (n : ℤ) ^ 7 ≡ n [ZMOD 7] := by exact_mod_cast fermat_little 7 (by decide) n`."
  have h7 : (n : ℤ) ^ 7 ≡ n [ZMOD 7] := by exact_mod_cast fermat_little 7 (by decide) n
  have h3' : (n : ℤ) ^ 3 ≡ n [ZMOD 3] := by exact_mod_cast fermat_little 3 (by decide) n
  have h2' : (n : ℤ) ^ 2 ≡ n [ZMOD 2] := by exact_mod_cast fermat_little 2 (by decide) n
  have h3 : (n : ℤ) ^ 7 ≡ n [ZMOD 3] :=
    calc (n : ℤ) ^ 7 = ((n : ℤ) ^ 3) ^ 2 * n := by ring
      _ ≡ (n : ℤ) ^ 2 * n [ZMOD 3] := (h3'.pow 2).mul_right _
      _ = (n : ℤ) ^ 3 := by ring
      _ ≡ n [ZMOD 3] := h3'
  have h2 : (n : ℤ) ^ 7 ≡ n [ZMOD 2] :=
    calc (n : ℤ) ^ 7 = ((n : ℤ) ^ 2) ^ 3 * n := by ring
      _ ≡ (n : ℤ) ^ 3 * n [ZMOD 2] := (h2'.pow 3).mul_right _
      _ = ((n : ℤ) ^ 2) ^ 2 := by ring
      _ ≡ (n : ℤ) ^ 2 [ZMOD 2] := h2'.pow 2
      _ ≡ n [ZMOD 2] := h2'
  have d7 := Int.ModEq.dvd h7.symm
  have d3 := Int.ModEq.dvd h3.symm
  have d2 := Int.ModEq.dvd h2.symm
  omega

/-!
# On paper
By Fermat's little theorem $n^7 \equiv n \pmod 7$, $n^3 \equiv n \pmod 3$ and $n^2 \equiv n \pmod 2$. Modulo
$3$: $n^7 = (n^3)^2 n \equiv n^2 \cdot n = n^3 \equiv n$. Modulo $2$: $n^7 = (n^2)^3 n \equiv n^3 \cdot n =
(n^2)^2 \equiv n^2 \equiv n$. So $2$, $3$ and $7$ all divide $n^7 - n$. They are pairwise coprime, so
their product $42$ divides it too.
-/
