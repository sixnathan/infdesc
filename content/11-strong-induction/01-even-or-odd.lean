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
id: strong-induction.even-or-odd
title: Two steps back
new_theorems: Nat.strong_induction_on
blocked_theorems: Nat.even_or_odd'
---

# Intro

**Strong induction.** To prove `P n` for every `n`, it is enough to prove `P n` *assuming
`P m` for every `m < n`*. No separate base case is needed: for `n = 0` the assumption is empty,
so you just have to prove `P 0` without help, and that case shows up naturally when you split
into cases.

In Lean:

    induction n using Nat.strong_induction_on with
    | _ n ih => ...

and then `ih : ∀ m < n, P m`. To use it at a smaller number `m`, write `ih m hm` where
`hm : m < n` (often `(by omega)` will provide `hm`).

**Example.** Every number is even or odd. If `n < 2`, check directly. Otherwise `n - 2` is
smaller, so it is `2k` or `2k + 1`, and then `n` is `2(k + 1)` or `2(k + 1) + 1`.
-/

/-- Every natural number $n$ can be written as $2k$ or $2k+1$. -/
theorem strong_even_or_odd (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  hint "Start strong induction: `induction n using Nat.strong_induction_on with`, then on
    the next line `| _ n ih =>`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "`ih` covers every `m < n`. Split into the small cases and the rest:
      `by_cases h : n < 2`."
    by_cases h : n < 2
    · hint "If `n` is `0` or `1`, then `k = 0` works."
      hint (hidden := true) "`use 0` and then `omega`."
      use 0
      omega
    · hint "Apply `ih` to `n - 2`: `obtain ⟨k, hk⟩ := ih (n - 2) (by omega)`."
      obtain ⟨k, hk⟩ := ih (n - 2) (by omega)
      hint "Now `n - 2` is `2 * k` or `2 * k + 1`. Which `k` works for `n`?"
      hint (hidden := true) "`use k + 1` and then `omega`."
      use k + 1
      omega

/-!
# Conclusion

Weak induction would have struggled here: knowing the claim for `n - 1` tells you about the
*other* parity. Strong induction let us jump back two steps.
-/
