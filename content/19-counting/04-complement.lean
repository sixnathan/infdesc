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
id: counting.complement
title: Counting what is left
new_theorems: Finset.card_sdiff_of_subset
disabled_tactics: simp norm_num decide
---

# Intro

Sometimes it is easier to count what you *don't* want. If $A \subseteq B$, then $B$ is the
disjoint union of $A$ and $B \setminus A$, so
$$|B \setminus A| = |B| - |A|.$$

In Lean this is

    Finset.card_sdiff_of_subset : A ⊆ B → (B \ A).card = B.card - A.card

(The difference `B \ A` is typed `\\`.) Here we count the elements of $B$ outside $A$.
-/

/-- If $A \subseteq B$, $|B| = 10$ and $|A| = 3$, then $|B \setminus A| = 7$. -/
theorem counting_complement (A B : Finset ℕ) (hAB : A ⊆ B) (hB : B.card = 10) (hA : A.card = 3) :
    (B \ A).card = 7 := by
  hint "Since `{hAB} : A ⊆ B`, the size of `B \\ A` can be written in terms of sizes you know."
  hint (hidden := true) "Rewrite with `Finset.card_sdiff_of_subset {hAB}`, then with `{hB}` and
  `{hA}`."
  hint (hidden := true) "Try `rw [Finset.card_sdiff_of_subset {hAB}, {hB}, {hA}]`."
  rw [Finset.card_sdiff_of_subset hAB, hB, hA]

/-!
# Conclusion

Subtraction in `ℕ` is truncated (`3 - 5 = 0`), which is why the lemma needs `A ⊆ B`: without it
the formula would be false.
-/
