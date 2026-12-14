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
difficulty: 2
tags: pigeonhole divisibility
---
-/

open Finset

/-- Among any $n + 1$ integers $a_0, \ldots, a_n$ (with $n \ge 1$) there are two, $a_i$ and $a_j$ with $i \ne j$, such that $n \mid a_i - a_j$. -/
theorem gym_residues (n : ℕ) (hn : 0 < n) (a : Fin (n + 1) → ℤ) :
    ∃ i j, i ≠ j ∧ (n : ℤ) ∣ a i - a j := by
  hint (hidden := true) "The holes are the $n$ remainders mod $n$. Send $i$ to the remainder of $a_i$, as a natural number in `range n`, and use `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`."
  hint (hidden := true) "`(a i % n).toNat` lands in `range n` by `Int.emod_nonneg` and `Int.emod_lt_of_pos`. Equal remainders give divisibility by `Int.ModEq.dvd`."
  hint (hidden := true) "Try `have hmaps : ∀ i ∈ (univ : Finset (Fin (n + 1))), (a i % n).toNat ∈ range n := by ...`."
  have hmaps : ∀ i ∈ (univ : Finset (Fin (n + 1))), (a i % n).toNat ∈ range n := by
    intro i _
    rw [mem_range]
    have h1 := Int.emod_nonneg (a i) (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (a i) (by omega : (0 : ℤ) < n)
    omega
  have hcard : (range n).card < (univ : Finset (Fin (n + 1))).card := by
    rw [card_range, card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, j, _, hij, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨i, j, hij, ?_⟩
  have h1 := Int.emod_nonneg (a i) (by omega : (n : ℤ) ≠ 0)
  have h2 := Int.emod_nonneg (a j) (by omega : (n : ℤ) ≠ 0)
  have h3 : a i % n = a j % n := by omega
  exact Int.ModEq.dvd h3.symm

/-!
# On paper
Each $a_i$ has a remainder $r_i \in \{0, 1, \ldots, n-1\}$ on division by $n$. There are $n + 1$
indices and only $n$ possible remainders, so by the pigeonhole principle $r_i = r_j$ for some
$i \ne j$. Writing $a_i = q_i n + r$ and $a_j = q_j n + r$, we get $a_i - a_j = (q_i - q_j)n$,
so $n \mid a_i - a_j$.
-/
