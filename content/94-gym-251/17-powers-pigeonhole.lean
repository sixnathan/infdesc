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
---
-/

/-- For every $n \ge 1$ there are $i < j$ with $n \mid 2^j - 2^i$. -/
theorem gym_251_powers_pigeonhole (n : ℕ) (hn : 0 < n) :
    ∃ i j : ℕ, i < j ∧ (n : ℤ) ∣ 2 ^ j - 2 ^ i := by
  hint (hidden := true) "The $n + 1$ numbers $2^0, …, 2^n$ have only $n$ possible remainders mod $n$. Then `Nat.modEq_iff_dvd` turns equal remainders into divisibility."
  hint (hidden := true) "Apply `Fintype.exists_ne_map_eq_of_card_lt` to `fun i : Fin (n + 1) => (⟨2 ^ (i : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n)`; the two indices may come in either order."
  hint (hidden := true) "Try `obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => (⟨2 ^ (i : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n)) (by simp)`."
  obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => (⟨2 ^ (i : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n)) (by simp)
  simp only [Fin.mk.injEq] at h
  have hd : ∀ i j : ℕ, 2 ^ i % n = 2 ^ j % n → (n : ℤ) ∣ 2 ^ j - 2 ^ i := by
    intro i j hij
    have := (Nat.modEq_iff_dvd).1 hij
    push_cast at this
    exact this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
  · exact ⟨x, y, hlt, hd _ _ h⟩
  · exact ⟨y, x, hlt, hd _ _ h.symm⟩

/-!
# On paper
Consider the $n + 1$ numbers $2^0, 2^1, \dots, 2^n$ and their remainders mod $n$, which lie in $\{0, \dots, n-1\}$, a set of $n$ values. By the pigeonhole principle two of them, $2^x$ and $2^y$ with $x \ne y$, have the same remainder. Name them so that $i < j$. Equal remainders mean $n \mid 2^j - 2^i$.
-/
