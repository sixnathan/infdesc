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
id: division.division-theorem
title: The division theorem
new_theorems: Nat.div_add_mod Nat.mod_lt Nat.dvd_iff_mod_eq_zero
disabled_theorems: Nat.div_add_mod Nat.mod_lt
blocked_theorems: Nat.mod_add_div Nat.div_add_mod' Nat.mod_add_div'
---

# Intro

The **division theorem**: if `b > 0`, every natural number `a` can be written as
`a = q * b + r` with a remainder `0 ≤ r < b`. (The quotient and remainder are unique too, but
here we prove existence.)
-/

/-- For $b > 0$, every $a \in \mathbb{N}$ can be written as $a = qb + r$ with $r < b$. -/
theorem division_theorem (a b : ℕ) (hb : 0 < b) : ∃ q r, a = q * b + r ∧ r < b := by
  hint "Think of counting up from `0`: how do the quotient and remainder of `a + 1` come from
    those of `a`?"
  hint (hidden := true) "Induct on `a`. In the step, add one to the remainder; if it reaches `b`,
    add one to the quotient instead and reset the remainder to `0`."
  hint (hidden := true) "Try `induction a with | zero => … | succ a ih => …`. (Induction, from the
    Induction world: prove the case `0`, then prove the case `a + 1` using `ih`, the case `a`.)"
  induction a with
  | zero =>
    hint "Which quotient and remainder give `0`?"
    hint (hidden := true) "Zero is `0 * b + 0`."
    hint (hidden := true) "`use 0, 0`, then prove the two parts (`constructor`, `ring`, …)."
    use 0, 0
    constructor
    · ring
    · exact hb
  | succ a ih =>
    hint "What does the induction hypothesis give you?"
    hint (hidden := true) "Unpack it to get `q`, `r` and the two facts about them:
      `obtain ⟨q, r, h, hr⟩ := ih`."
    obtain ⟨q, r, h, hr⟩ := ih
    hint "`a + 1 = q * b + (r + 1)`. When is `r + 1` a valid remainder?"
    hint (hidden := true) "Split on whether `r + 1 < b`."
    hint (hidden := true) "`by_cases hr' : r + 1 < b`."
    by_cases hr' : r + 1 < b
    · hint "Here `r + 1` is a valid remainder."
      hint (hidden := true) "The remainder grows by one; the quotient stays."
      hint (hidden := true) "`use q, r + 1`, then `constructor`; the equation follows from `h`
      by `rw [h]` and `ring`, or by `linarith`."
      use q, r + 1
      constructor
      · rw [h]
        ring
      · exact hr'
    · hint "Here `r + 1` is too big. What exactly is it?"
      hint (hidden := true) "`r + 1 = b` (since `r < b`). The quotient goes up by one and the
        remainder resets to `0`."
      hint (hidden := true) "First `have hrb : r + 1 = b := by omega`, then `use q + 1, 0`."
      have hrb : r + 1 = b := by omega
      use q + 1, 0
      constructor
      · rw [h, ← hrb]
        ring
      · exact hb

/-!
# Conclusion

In Lean the quotient and remainder have names: `a / b` and `a % b` (on ℕ, `/` rounds down).
The library's version of this theorem is `Nat.div_add_mod a b : b * (a / b) + a % b = a`,
together with `Nat.mod_lt a hb : a % b < b`.

Divisibility is "remainder zero": `Nat.dvd_iff_mod_eq_zero : k ∣ n ↔ n % k = 0`.
-/
