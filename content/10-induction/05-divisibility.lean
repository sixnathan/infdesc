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
id: induction.divisibility
title: Divisible by three
disabled_tactics: decide omega
---

# Intro

Induction can prove divisibility facts too. **Claim.** $3 \mid n^3 + 2n$ for every $n$.

Recall that `a ∣ b` (type `∣` as `\mid`) means there is a `c` with `b = a * c`. So a
hypothesis `h : a ∣ b` can be taken apart with `obtain`, and a goal `a ∣ b` proved with
`use`.
-/

open Nat

/-- For every natural number $n$, $3$ divides $n^3 + 2n$. -/
theorem induction_divisibility (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  hint "The claim is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "`0 ^ 3 + 2 * 0` is `0`."
    hint (hidden := true) "`3 ∣ 0`, and `norm_num` can check this."
    hint (hidden := true) "Try `norm_num`."
    norm_num
  | succ k ih =>
    hint "What does `ih` give you?"
    hint (hidden := true) "`ih : 3 ∣ k ^ 3 + 2 * k` gives a `c` with `k ^ 3 + 2 * k = 3 * c`."
    hint (hidden := true) "Try `obtain ⟨c, hc⟩ := ih`."
    obtain ⟨c, hc⟩ := ih
    hint "Which multiple of `3` is `(k + 1) ^ 3 + 2 * (k + 1)`? Expand it and compare with `hc`."
    hint (hidden := true) "`(k + 1) ^ 3 + 2 * (k + 1) = (k ^ 3 + 2 * k) + 3 * (k ^ 2 + k + 1)`."
    hint (hidden := true) "Try `use c + k ^ 2 + k + 1`."
    use c + k ^ 2 + k + 1
    hint "How does the goal follow from `hc`?"
    hint (hidden := true) "Linearly, treating `k ^ 3` and `k ^ 2` as unknowns."
    hint (hidden := true) "Try `linarith`."
    linarith

/-!
# Conclusion

`linarith` can use hypotheses containing powers and products: it treats each different
monomial, like `k ^ 3` or `k * c`, as a separate unknown.
-/
