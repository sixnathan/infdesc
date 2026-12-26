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
goal_form: intro hn
---

# Intro

With 4-cent and 5-cent stamps you can pay every amount from 12 cents on:

$$\forall n \ge 12,\ \exists a, b,\ n = 4a + 5b.$$

To give two witnesses at once:

```
use a, b
```
-/

/-- Every amount of at least $12$ can be paid with stamps of $4$ and $5$. -/
theorem strong_postage (n : ℕ) :
    12 ≤ n → ∃ a b, n = 4 * a + 5 * b := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hn`."
  intro hn
  hint "Which kind of induction lets you step back further than one?"
  hint (hidden := true) "Strong induction on `n`."
  hint (hidden := true) "Try `induction n using Nat.strong_induction_on with`, then `| _ n ih =>`."
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    hint "If `n - 4` can be paid, so can `n`. When does that fail?"
    hint (hidden := true) "It needs `n - 4 ≥ 12`, so check `n ≤ 15` by hand."
    hint (hidden := true) "Try `by_cases h : n ≤ 15`."
    by_cases h : n ≤ 15
    · hint "Only four values of `n` are possible now."
      hint (hidden := true) "Try `interval_cases n`."
      interval_cases n
      · hint "How do you pay 12 cents?"
        hint (hidden := true) "Try `use 3, 0`."
        use 3, 0
      · hint "How do you pay 13 cents?"
        hint (hidden := true) "Try `use 2, 1`."
        use 2, 1
      · hint "How do you pay 14 cents?"
        hint (hidden := true) "Try `use 1, 2`."
        use 1, 2
      · hint "How do you pay 15 cents?"
        hint (hidden := true) "Try `use 0, 3`."
        use 0, 3
    · hint "Now `n ≥ 16`. Which smaller amount can you pay, by `ih`?"
      hint (hidden := true) "`ih (n - 4)` needs `n - 4 < n` and `12 ≤ n - 4`."
      hint (hidden := true) "Try `obtain ⟨a, b, hab⟩ := ih (n - 4) (by omega) (by omega)`."
      obtain ⟨a, b, hab⟩ := ih (n - 4) (by omega) (by omega)
      hint "How do you pay `n` if you can pay `n - 4`?"
      hint (hidden := true) "One more 4-cent stamp."
      hint (hidden := true) "Try `use a + 1, b`, then `omega`."
      use a + 1, b
      omega

/-!
# Conclusion

The step jumps back four, so 12, 13, 14 and 15 each need their own check. There are as many base cases as the step reaches back.

# On paper
By strong induction on $n$. If $12 \le n \le 15$, we check directly: $12 = 4 \cdot 3$, $13 = 4 \cdot 2 + 5 \cdot 1$, $14 = 4 \cdot 1 + 5 \cdot 2$, $15 = 5 \cdot 3$. If $n \ge 16$, then $12 \le n - 4 < n$, so by the induction hypothesis $n - 4 = 4a + 5b$ for some $a, b \in \mathbb{N}$. Then $n = 4(a+1) + 5b$.
-/
