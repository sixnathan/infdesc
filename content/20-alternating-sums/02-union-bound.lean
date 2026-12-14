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
id: alternating-sums.union-bound
title: A union is at most the sum
disabled_theorems: Finset.card_union_le
---

# Intro

**The union bound.** Since $|A \cap B| \ge 0$, inclusion–exclusion gives
$$|A \cup B| \le |A| + |B|.$$

> Mathlib's own lemma for the bound is switched off here.
-/

/-- For finite sets, $|A \cup B| \le |A| + |B|$. -/
theorem alternating_sums_union_bound (A B : Finset ℕ) : (A ∪ B).card ≤ A.card + B.card := by
  hint "Inclusion–exclusion is an equation, and sizes are never negative."
  hint (hidden := true) "State inclusion–exclusion for `A` and `B`, as before."
  hint (hidden := true) "Try `have h := Finset.card_union_add_card_inter A B`."
  have h := Finset.card_union_add_card_inter A B
  hint "The rest is arithmetic."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

`omega` knows that a natural number such as `(A ∩ B).card` is never negative. That is the whole
proof.

# On paper
By inclusion–exclusion, $|A \cup B| + |A \cap B| = |A| + |B|$. Since $|A \cap B| \ge 0$, it follows that $|A \cup B| \le |A \cup B| + |A \cap B| = |A| + |B|$.
-/
