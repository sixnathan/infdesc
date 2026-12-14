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

`a ∣ b` means `b = a * c` for some `c`. Take a hypothesis `a ∣ b` apart with `obtain`, and
prove a goal `a ∣ b` with `use`.

Type `\mid` for ∣.
-/

open Nat

/-- For every natural number $n$, $3$ divides $n^3 + 2n$. -/
theorem induction_divisibility (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  hint "The claim is about every natural number `n`."
  hint (hidden := true) "Try `induction n with | zero => ... | succ k ih => ...`."
  induction n with
  | zero =>
    hint "`0 ^ 3 + 2 * 0` is `0`."
    hint (hidden := true) "`3 ∣ 0`, and `norm_num` can check it."
    hint (hidden := true) "Try `norm_num`."
    norm_num
  | succ k ih =>
    hint "What does `ih` give you?"
    hint (hidden := true) "A `c` with `k ^ 3 + 2 * k = 3 * c`."
    hint (hidden := true) "Try `obtain ⟨c, hc⟩ := ih`."
    obtain ⟨c, hc⟩ := ih
    hint "Which multiple of `3` is the new expression? Compare with `hc`."
    hint (hidden := true) "It is `(k ^ 3 + 2 * k) + 3 * (k ^ 2 + k + 1)`."
    hint (hidden := true) "Try `use c + k ^ 2 + k + 1`."
    use c + k ^ 2 + k + 1
    hint "How does the goal follow from `hc`?"
    hint (hidden := true) "Linearly, treating `k ^ 3` and `k ^ 2` as unknowns."
    hint (hidden := true) "Try `linarith`."
    linarith

/-!
# Conclusion

`linarith` treats each monomial, like `k ^ 3` or `k * c`, as a separate unknown, so it can use hypotheses with powers and products.

# On paper
By induction on $n$. For $n = 0$, $0^3 + 2 \cdot 0 = 0 = 3 \cdot 0$. Suppose $3 \mid k^3 + 2k$, say $k^3 + 2k = 3c$. Expanding,
$$(k+1)^3 + 2(k+1) = (k^3 + 2k) + 3(k^2 + k + 1) = 3(c + k^2 + k + 1),$$
so $3 \mid (k+1)^3 + 2(k+1)$. By induction, $3 \mid n^3 + 2n$ for every $n$.
-/
