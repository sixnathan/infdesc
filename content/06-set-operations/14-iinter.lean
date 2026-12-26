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
id: set-operations.iinter
title: Indexed intersections
new_theorems: Set.mem_iInter
new_definitions: Set.iInter
disabled_tactics: simp
goal_form: intro h j
---

# Intro

The intersection `⋂ i, A i` holds the elements that lie in **every** `A i`.

**Example.** Take $A_1 = \{1, 2, 3\}$, $A_2 = \{2, 3, 4\}$ and $A_3 = \{3, 4, 5\}$ again. Only
$3$ is in all three, so $\bigcap_i A_i = \{3\}$. The union was $\{1, 2, 3, 4, 5\}$.

So a union is a “there exists”, and an intersection is a “for all”:

```
Set.mem_iUnion : x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i
Set.mem_iInter : x ∈ ⋂ i, A i ↔ ∀ i, x ∈ A i
```

There are two claims to prove:

- If every set of the family fits inside `B`, so does their union. In the example,
  $B = \{0, 1, \dots, 9\}$ would do.
- The intersection fits inside any one set `A j` you pick. In the example, $\{3\}$ is inside
  each of the three.

The `i` in `⋃ i` and `⋂ i` is only a placeholder, while `j` is one fixed index.

Type `\I` or `\bigcap` for ⋂.
-/

/-- If $A_i \subseteq B$ for every $i$, then $\bigcup_i A_i \subseteq B$, and $\bigcap_i A_i \subseteq A_j$ for each $j$. -/
theorem setops_iUnion_iInter {α I : Type} (A : I → Set α) (B : Set α) :
    (∀ i, A i ⊆ B) → ∀ j : I, (⋃ i, A i) ⊆ B ∧ (⋂ i, A i) ⊆ A j := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h j`."
  intro h j
  hint "How many claims are there?"
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Take an element of the union. What does its membership mean?"
    hint (hidden := true) "Introduce `x` and `hx`, then unfold `hx` with `Set.mem_iUnion`."
    hint (hidden := true) "Try `intro x hx`, then `rw [Set.mem_iUnion] at hx`."
    intro x hx
    rw [Set.mem_iUnion] at hx
    hint "`hx` is an existential. How do you use one?"
    hint (hidden := true) "Try `obtain ⟨i, hi⟩ := hx`."
    obtain ⟨i, hi⟩ := hx
    hint "Which hypothesis gets you from `A i` into `B`?"
    hint (hidden := true) "Try `exact h i hi`."
    exact h i hi
  · hint "Take an element of the intersection. What does its membership mean?"
    hint (hidden := true) "Introduce `x` and `hx`, then unfold `hx` with `Set.mem_iInter`."
    hint (hidden := true) "Try `intro x hx`, then `rw [Set.mem_iInter] at hx`."
    intro x hx
    rw [Set.mem_iInter] at hx
    hint "`hx` is a `∀`. How do you use one?"
    hint (hidden := true) "`hx` says `x` is in `A i` for every `i`. Which index does the goal care about? Give `hx` that index, like an argument to a function."
    hint (hidden := true) "Try `exact hx j`."
    exact hx j

/-!
# Conclusion

Knowing `x` is in a union gives you *some* index, and you don't get to choose it: `obtain`
names it. Knowing `x` is in an intersection covers *every* index, so you choose: `hx j`.

# On paper
For the first part, let $x \in \bigcup_i A_i$. Then $x \in A_i$ for some index $i$. By hypothesis $A_i \subseteq B$, so $x \in B$. Hence $\bigcup_i A_i \subseteq B$.

For the second part, let $x \in \bigcap_i A_i$. Then $x \in A_i$ for every index $i$, and in particular for $i = j$. So $x \in A_j$, and hence $\bigcap_i A_i \subseteq A_j$.
-/
