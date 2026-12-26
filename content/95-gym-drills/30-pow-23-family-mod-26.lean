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
id: gym-drills.pow-23-family-mod-26
title: 23 to the power 6n + 3 modulo 26
difficulty: 2
tags: congruences number-theory
needs: modular
---
-/

/-- For every natural number $n$, $23^{6n + 3} \equiv 25 \pmod{26}$. -/
theorem drill_pow_23_family_mod_26 (n : ℕ) : 23 ^ (6 * n + 3) ≡ 25 [MOD 26] := by
  hint (hidden := true) "First check $23^{6} \\equiv 1 \\pmod{26}$; then $23^{6n + 3} = (23^{6})^n \\cdot 23^{3}$."
  hint (hidden := true) "Prove `h : 23 ^ 6 ≡ 1 [MOD 26]` by `decide`, raise it to the power `n` with `Nat.ModEq.pow` and multiply by `23 ^ 3` with `Nat.ModEq.mul_right`, in a `calc`."
  hint (hidden := true) "Try `rw [pow_add, pow_mul]`."
  rw [pow_add, pow_mul]
  have h : 23 ^ 6 ≡ 1 [MOD 26] := by decide
  calc (23 ^ 6) ^ n * 23 ^ 3 ≡ 1 ^ n * 23 ^ 3 [MOD 26] := (h.pow n).mul_right _
    _ = 23 ^ 3 := by rw [one_pow, one_mul]
    _ ≡ 25 [MOD 26] := by decide

/-!
# On paper
Work modulo $26$. Computing successive powers of $23$ shows $23^{6} \equiv 1$ (the first such power; Euler's theorem guarantees one dividing $\varphi(26)$ since $\gcd(23, 26) = 1$). Hence for every $n$, $23^{6n + 3} = (23^{6})^n \cdot 23^{3} \equiv 1^n \cdot 23^{3} = 23^{3} \equiv 25 \pmod{26}$, using that congruences can be raised to powers and multiplied, and a direct computation of $23^{3} \bmod 26$.
-/
