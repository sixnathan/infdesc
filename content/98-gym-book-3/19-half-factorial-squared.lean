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
id: gym-book-3.half-factorial-squared
title: "The square of ((p − 1)/2)!"
difficulty: 3
tags: wilson modular number-theory factorial
needs: modular induction
goal_form: intro hp hodd wilson
---
-/

open Finset Nat

/-- Let $p$ be an odd positive prime, and recall Wilson's theorem, $(p-1)! \equiv -1 \pmod p$. Then $\left(\left(\frac{p-1}{2}\right)!\right)^2 \equiv (-1)^{\frac{p+1}{2}} \pmod p$. (Book, Exercise 7.3.41) -/
theorem book3_half_factorial_squared (p : ℕ) :
    p.Prime → p % 2 = 1 → ∀ (wilson : ((p - 1)! : ℤ) ≡ -1 [ZMOD p]), (((p - 1) / 2)! : ℤ) ^ 2 ≡ (-1) ^ ((p + 1) / 2) [ZMOD p] := by
  hint (hidden := true) "Try `intro hp hodd wilson`."
  intro hp hodd wilson
  hint (hidden := true) "Facts not met in the story: `Nat.descFactorial_eq_prod_range n k : n.descFactorial k = ∏ i ∈ range k, (n - i)`, `Nat.factorial_mul_descFactorial : k ≤ n → (n - k)! * n.descFactorial k = n !` and `Finset.prod_range_succ f n : ∏ x ∈ range (n + 1), f x = (∏ x ∈ range n, f x) * f n`."
  hint (hidden := true) "Write $p = 2h + 1$. Then $(2h)! = h! \\cdot \\prod_{j<h} (2h - j)$, and $2h - j \\equiv -(j+1) \\pmod p$, so the product is $\\equiv (-1)^h h!$. Wilson then gives $(-1)^h (h!)^2 \\equiv -1$."
  hint (hidden := true) "The two `descFactorial` facts split $(2h)!$; prove the congruence for the product by induction with `Finset.prod_range_succ`; finish with a `calc` and `Int.ModEq.mul_left`."
  hint (hidden := true) "Try `obtain ⟨h, rfl⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩`."
  obtain ⟨h, rfl⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  have e1 : (2 * h + 1 - 1) / 2 = h := by omega
  have e2 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  have e3 : 2 * h + 1 - 1 = 2 * h := by omega
  rw [e1, e2]
  rw [e3] at wilson
  have split : (2 * h)! = h ! * ∏ j ∈ range h, (2 * h - j) := by
    rw [← Nat.descFactorial_eq_prod_range, ← Nat.factorial_mul_descFactorial (by omega : h ≤ 2 * h)]
    rw [show 2 * h - h = h by omega]
  have prod : ∀ m ≤ h, ((∏ j ∈ range m, (2 * h - j) : ℕ) : ℤ) ≡ (-1) ^ m * (m ! : ℤ)
      [ZMOD (2 * h + 1 : ℕ)] := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      have hc : ((2 * h - m : ℕ) : ℤ) ≡ -((m : ℤ) + 1) [ZMOD (2 * h + 1 : ℕ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have := Int.ModEq.mul (ih (by omega)) hc
      push_cast at this
      calc _ ≡ (-1) ^ m * (m ! : ℤ) * -((m : ℤ) + 1) [ZMOD (2 * h + 1 : ℕ)] := this
        _ = _ := by ring
  rw [split, Nat.cast_mul] at wilson
  have hh : ((-1 : ℤ) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc ((h ! : ℕ) : ℤ) ^ 2 = ((-1 : ℤ) ^ h) ^ 2 * (h ! : ℤ) ^ 2 := by rw [hh, one_mul]
    _ = (-1) ^ h * ((h ! : ℤ) * ((-1) ^ h * (h ! : ℤ))) := by ring
    _ ≡ (-1) ^ h * ((h ! : ℤ) * ((∏ j ∈ range h, (2 * h - j) : ℕ) : ℤ)) [ZMOD (2 * h + 1 : ℕ)] :=
        Int.ModEq.mul_left _ (Int.ModEq.mul_left _ (prod h le_rfl).symm)
    _ ≡ (-1) ^ h * (-1) [ZMOD (2 * h + 1 : ℕ)] := Int.ModEq.mul_left _ wilson
    _ = (-1) ^ (h + 1) := by ring

/-!
# On paper
Write $p = 2h + 1$, so $\frac{p-1}{2} = h$ and $\frac{p+1}{2} = h + 1$. Split $(p-1)! = (2h)!$ as
$h! \cdot (h+1)(h+2)\cdots(2h)$. The second factor is $\prod_{j=1}^{h} (p - j) \equiv \prod_{j=1}^{h} (-j) = (-1)^h h! \pmod p$.
So by Wilson, $-1 \equiv (p-1)! \equiv (-1)^h (h!)^2$. Multiplying by $(-1)^h$ and using $(-1)^{2h} = 1$ gives
$(h!)^2 \equiv (-1)^{h+1} \pmod p$.
-/
