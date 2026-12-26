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
id: gym-251.powers-pigeonhole
title: Repeating powers
difficulty: 3
tags: pigeonhole modular
needs: counting division
goal_form: intro hn
---
-/

open Finset

/-- For every $n \ge 1$ there are $i < j$ with $n \mid 2^j - 2^i$. -/
theorem gym_251_powers_pigeonhole (n : ℕ) :
    0 < n → ∃ i j : ℕ, i < j ∧ (n : ℤ) ∣ 2 ^ j - 2 ^ i := by
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint (hidden := true) "The $n + 1$ numbers $2^0, …, 2^n$ have only $n$ possible remainders mod $n$. Equal remainders, with `Nat.div_add_mod`, give the divisibility; the two exponents may come in either order."
  hint (hidden := true) "First prove `∀ u v : ℕ, u % n = v % n → (n : ℤ) ∣ (v : ℤ) - u`. Then use `exists_ne_map_eq_of_card_lt_of_maps_to` with `s := range (n + 1)`, `t := range n` and `f := fun i => 2 ^ i % n`."
  hint (hidden := true) "Try `have hd : ∀ u v : ℕ, u % n = v % n → (n : ℤ) ∣ (v : ℤ) - u := by ...`."
  have hd : ∀ u v : ℕ, u % n = v % n → (n : ℤ) ∣ (v : ℤ) - u := by
    intro u v huv
    have eu := Nat.div_add_mod u n
    have ev := Nat.div_add_mod v n
    rw [huv] at eu
    have eu' : ((n * (u / n) + v % n : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast eu
    have ev' : ((n * (v / n) + v % n : ℕ) : ℤ) = (v : ℤ) := by exact_mod_cast ev
    rw [Nat.cast_add, Nat.cast_mul] at eu' ev'
    use (v / n : ℕ) - (u / n : ℕ)
    linarith
  have hc : (range n).card < (range (n + 1)).card := by
    rw [card_range, card_range]
    omega
  have hm : Set.MapsTo (fun i => 2 ^ i % n) ↑(range (n + 1)) ↑(range n) := by
    intro x _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hn
  obtain ⟨x, -, y, -, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  by_cases hlt : x < y
  · refine ⟨x, y, hlt, ?_⟩
    exact_mod_cast hd _ _ h
  · refine ⟨y, x, by omega, ?_⟩
    exact_mod_cast hd _ _ h.symm

/-!
# On paper
Consider the $n + 1$ numbers $2^0, 2^1, \dots, 2^n$ and their remainders mod $n$, which lie in $\{0, \dots, n-1\}$, a set of $n$ values. By the pigeonhole principle two of them, $2^x$ and $2^y$ with $x \ne y$, have the same remainder. Name them so that $i < j$. Equal remainders mean $n \mid 2^j - 2^i$.
-/
