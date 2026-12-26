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
id: gym-counting.residues
title: Two with the same remainder
difficulty: 3
tags: pigeonhole divisibility
needs: counting division
goal_form: intro hn a
---
-/

open Finset

/-- Among any $n + 1$ natural numbers $a_0, \ldots, a_n$ (with $n \ge 1$) there are two, $a_i$ and $a_j$ with $i \ne j$, such that $n \mid a_i - a_j$ in $\mathbb{Z}$. -/
theorem gym_residues (n : ℕ) :
    0 < n → ∀ (a : Fin (n + 1) → ℕ), ∃ i j, i ≠ j ∧ (n : ℤ) ∣ (a i : ℤ) - (a j : ℤ) := by
  hint (hidden := true) "Try `intro hn a`."
  intro hn a
  hint (hidden := true) "The holes are the $n$ remainders mod $n$: send $i$ to `a i % n` in `range n`. Equal remainders, with `Nat.div_add_mod`, give the divisibility."
  hint (hidden := true) "Prove `(range n).card < (univ : Finset (Fin (n + 1))).card` (`simp`) and `Set.MapsTo (fun i => a i % n) ↑univ ↑(range n)`, then use `exists_ne_map_eq_of_card_lt_of_maps_to`. For the divisibility, `use a i / n - a j / n`, after casting the two equations `Nat.div_add_mod` to ℤ with `exact_mod_cast` and `Nat.cast_add`, `Nat.cast_mul`."
  hint (hidden := true) "Try `have hc : (range n).card < (univ : Finset (Fin (n + 1))).card := by simp`."
  have hc : (range n).card < (univ : Finset (Fin (n + 1))).card := by simp
  have hm : Set.MapsTo (fun i => a i % n) ↑(univ : Finset (Fin (n + 1))) ↑(range n) := by
    intro x _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hn
  obtain ⟨i, -, j, -, hij, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  refine ⟨i, j, hij, ?_⟩
  have ei := Nat.div_add_mod (a i) n
  have ej := Nat.div_add_mod (a j) n
  rw [h] at ei
  have ei' : ((n * (a i / n) + a j % n : ℕ) : ℤ) = (a i : ℤ) := by exact_mod_cast ei
  have ej' : ((n * (a j / n) + a j % n : ℕ) : ℤ) = (a j : ℤ) := by exact_mod_cast ej
  rw [Nat.cast_add, Nat.cast_mul] at ei' ej'
  use (a i / n : ℕ) - (a j / n : ℕ)
  linarith

/-!
# On paper
Each $a_i$ has a remainder $r_i \in \{0, 1, \ldots, n-1\}$ on division by $n$. There are $n + 1$
indices and only $n$ possible remainders, so by the pigeonhole principle $r_i = r_j$ for some
$i \ne j$. Writing $a_i = q_i n + r$ and $a_j = q_j n + r$, we get $a_i - a_j = (q_i - q_j)n$,
so $n \mid a_i - a_j$.
-/
