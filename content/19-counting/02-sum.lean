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
id: counting.sum
title: The sum principle
disabled_tactics: simp norm_num decide
---

# Intro

If a finite set splits into two pieces that do not overlap, its size is the sum of the sizes of
the pieces. This is the **sum principle**: for disjoint $A$ and $B$,
$$|A \cup B| = |A| + |B|.$$

Lean's `Disjoint A B` says the two finsets have no element in common. The sum principle is

    Finset.card_union_of_disjoint : Disjoint A B → (A ∪ B).card = A.card + B.card

It takes the disjointness proof as an argument: given `hXY : Disjoint X Y` you write
`rw [Finset.card_union_of_disjoint hXY]`.
-/

/-- If $A$ and $B$ are disjoint with $|A| = 3$ and $|B| = 4$, then $|A \cup B| = 7$. -/
theorem counting_sum (A B : Finset ℕ) (h : Disjoint A B) (hA : A.card = 3) (hB : B.card = 4) :
    (A ∪ B).card = 7 := by
  hint "`A` and `B` don't overlap. What does that tell you about the size of `A ∪ B`?"
  hint (hidden := true) "Use the sum principle, giving it the disjointness hypothesis `{h}`."
  hint (hidden := true) "Try `rw [Finset.card_union_of_disjoint {h}]`."
  rw [Finset.card_union_of_disjoint h]
  hint "You know both sizes on the left."
  hint (hidden := true) "Try `rw [{hA}, {hB}]`."
  rw [hA, hB]

/-!
# Conclusion

After rewriting with `hA` and `hB` the goal became `3 + 4 = 7`, which `rw` closed by itself: it
tries `rfl` when it finishes.

Without disjointness the formula fails, because elements in $A \cap B$ get counted twice. The
next world fixes that with inclusion–exclusion.
-/
