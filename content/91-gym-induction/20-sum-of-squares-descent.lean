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
id: gym-induction.sum-of-squares-descent
title: Infinite descent
difficulty: 2
tags: descent strong-induction
needs: strong-induction
goal_form: intro hsq
---
-/

/-- Given that every square leaves remainder $0$ or $1$ on division by $3$, and remainder $0$ only for multiples of $3$: if $x, y, z \in \mathbb{N}$ and $x^2 + y^2 = 3z^2$, then $x = y = z = 0$. -/
theorem gym_induction_sum_of_squares_descent :
    (∀ x : ℕ, (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ x ^ 2 % 3 = 1) → ∀ z x y : ℕ, x ^ 2 + y ^ 2 = 3 * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0 := by
  hint (hidden := true) "Try `intro hsq`."
  intro hsq
  hint (hidden := true) "By `hsq`, $x = 3a$ and $y = 3b$; then $z = 3c$, and dividing by $3$ gives a smaller solution. Use strong induction on $z$."
  hint (hidden := true) "`rcases hsq x with hx | hx`, the same for `y`, and `omega` sees the remainders. For $z$: $z^2 = 3(a^2 + b^2)$, and `hsq z` again."
  hint (hidden := true) "Try `intro z`, then `induction z using Nat.strong_induction_on with | _ z ih => ...`."
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro x y h
    have hx : x % 3 = 0 := by
      rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;> omega
    have hy : y % 3 = 0 := by
      rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;> omega
    obtain ⟨a, rfl⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = 3 * b := ⟨y / 3, by omega⟩
    have h' : z ^ 2 = 3 * (a ^ 2 + b ^ 2) := by nlinarith
    have hz : z % 3 = 0 := by
      rcases hsq z with hz | hz <;> omega
    obtain ⟨c, rfl⟩ : ∃ c, z = 3 * c := ⟨z / 3, by omega⟩
    by_cases hc : c = 0
    · rw [hc] at h
      have : a = 0 ∧ b = 0 := by constructor <;> nlinarith
      omega
    · have habc : a ^ 2 + b ^ 2 = 3 * c ^ 2 := by nlinarith
      obtain ⟨ha, hb, hc'⟩ := ih c (by omega) a b habc
      omega

/-!
# On paper
By strong induction on $z$. Every square is $0$ or $1$ modulo $3$, and $x^2 + y^2 \equiv 0 \pmod 3$, so both squares are $0$ modulo $3$, hence $x = 3a$, $y = 3b$. Then $9(a^2 + b^2) = 3z^2$, so $z^2 = 3(a^2 + b^2)$ is $0$ modulo $3$, and $z = 3c$. Dividing by $9$: $a^2 + b^2 = 3c^2$. If $c = 0$ then $a = b = 0$. Otherwise $c < z$, so by the hypothesis $a = b = c = 0$, contradicting $c \neq 0$; either way $x = y = z = 0$. Equivalently: a nonzero solution would yield an infinite descending chain of nonzero solutions.
-/
