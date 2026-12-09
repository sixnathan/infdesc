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
id: strong-induction.postage
title: Stamps (several base cases)
---

# Intro

With stamps worth 4 and 5 cents, which amounts can you pay exactly? From 12 cents on, all of
them:

$$\forall n \ge 12,\ \exists a, b,\ n = 4a + 5b.$$

Use strong induction, going **four** steps back: if `n - 4` can be paid, add one more 4-cent
stamp. That leaves four base cases, `12, 13, 14, 15`, which you check by hand.

To give two witnesses at once, write `use a, b`.
-/

/-- Every amount of at least $12$ can be paid with stamps of $4$ and $5$. -/
theorem strong_postage (n : ℕ) (hn : 12 ≤ n) : ∃ a b, n = 4 * a + 5 * b := by
  hint "Strong induction on `n`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "Base cases first: `by_cases h : n ≤ 15`."
    by_cases h : n ≤ 15
    · hint "Now `12 ≤ n ≤ 15`: `interval_cases n` gives one goal per value."
      interval_cases n
      · hint (hidden := true) "`12 = 4 * 3 + 5 * 0`, so `use 3, 0`."
        use 3, 0
      · hint (hidden := true) "`use 2, 1`"
        use 2, 1
      · hint (hidden := true) "`use 1, 2`"
        use 1, 2
      · hint (hidden := true) "`use 0, 3`"
        use 0, 3
    · hint "Now `n ≥ 16`, so `n - 4 ≥ 12`. Use `ih` at `n - 4`. It needs two proofs: that
        `n - 4 < n` and that `12 ≤ n - 4`."
      hint (hidden := true) "`obtain ⟨a, b, hab⟩ := ih (n - 4) (by omega) (by omega)`"
      obtain ⟨a, b, hab⟩ := ih (n - 4) (by omega) (by omega)
      hint "One more 4-cent stamp."
      hint (hidden := true) "`use a + 1, b` and then `omega`."
      use a + 1, b
      omega

/-!
# Conclusion

Why four base cases? The step jumps back by four, so for the argument to reach every number
from 12 on, each of 12, 13, 14, 15 needs its own check. The number of base cases always
matches how far back the step reaches.
-/
