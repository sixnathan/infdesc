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
id: gym-number-theory.no-square-two-mod-three
title: "No square is 2 mod 3"
difficulty: 2
tags: diophantine modular
needs: numbers
---
-/

/-- The equation $x^2 = 3y + 2$ has no integer solutions. -/
theorem gym_nt_no_square_two_mod_three : ¬ ∃ x y : ℤ, x ^ 2 = 3 * y + 2 := by
  hint (hidden := true) "Reduce modulo $3$: write $x = 3k + r$ with $r \\in \\{0, 1, 2\\}$ and compute $x^2$ modulo $3$."
  hint (hidden := true) "For each remainder, get `k` with `x = 3 * k + r` from `⟨x / 3, by omega⟩`, expand with `ring` and finish with `omega`."
  hint (hidden := true) "Try `rintro ⟨x, y, h⟩`."
  rintro ⟨x, y, h⟩
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hx | hx | hx
  · obtain ⟨k, rfl⟩ : ∃ k, x = 3 * k := ⟨x / 3, by omega⟩
    have e : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, x = 3 * k + 1 := ⟨x / 3, by omega⟩
    have e : (3 * k + 1) ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 := by ring
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, x = 3 * k + 2 := ⟨x / 3, by omega⟩
    have e : (3 * k + 2) ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 := by ring
    omega

/-!
# On paper
Suppose $x^2 = 3y + 2$, so $x^2 \equiv 2 \pmod 3$. Write $x = 3k + r$ with $r \in \{0, 1, 2\}$. Then
$x^2 = 9k^2 + 6kr + r^2 \equiv r^2 \pmod 3$, and $r^2 \in \{0, 1, 4\}$ is congruent to $0$, $1$ or $1$.
So $x^2 \not\equiv 2 \pmod 3$, a contradiction.
-/
