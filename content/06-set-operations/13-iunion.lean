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
id: set-operations.iunion
title: Indexed unions
new_theorems: Set.mem_iUnion
new_definitions: Set.iUnion
disabled_tactics: simp
---

# Intro

**Definition.** A *family* of sets indexed by $I$ gives a set $A_i$ for each index $i \in I$;
in Lean it is a function `A : I → Set α`. Its *union* holds the elements that lie in
**at least one** $A_i$:
$$\bigcup_{i \in I} A_i = \{x \mid \exists i \in I,\ x \in A_i\}$$

**Example.** With three indices, let $A_1 = \{1, 2, 3\}$, $A_2 = \{2, 3, 4\}$ and
$A_3 = \{3, 4, 5\}$. Then $\bigcup_i A_i = \{1, 2, 3, 4, 5\}$.

```
Set.mem_iUnion : x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i
```

Type `\U` or `\bigcup` for ⋃.
-/

/-- Each set of a family is contained in its union: $A_i \subseteq \bigcup_{j \in I} A_j$. -/
theorem setops_subset_iUnion {α I : Type} (A : I → Set α) (i : I) : A i ⊆ ⋃ j, A j := by
  hint "What does `⊆` ask you to do?"
  hint (hidden := true) "Try `intro x hx`."
  intro x hx
  hint "What does membership of `⋃ j, A j` mean?"
  hint (hidden := true) "Rewrite with `Set.mem_iUnion` to see the `∃`."
  hint (hidden := true) "Try `rw [Set.mem_iUnion]`."
  rw [Set.mem_iUnion]
  hint "What does an `∃` goal ask you to provide?"
  hint (hidden := true) "Which index do you know `x` lies in?"
  hint (hidden := true) "Try `use i`."
  use i

/-!
# Conclusion

An indexed union is an `∃`. `use i` supplied the index, and Lean closed `x ∈ A i` with
`hx` on its own.

# On paper
Let $x \in A_i$. Then there exists an index, namely $i$, such that $x$ is in the corresponding set of the family. By definition of the union of a family, $x \in \bigcup_{j \in I} A_j$. Hence $A_i \subseteq \bigcup_{j \in I} A_j$.
-/
