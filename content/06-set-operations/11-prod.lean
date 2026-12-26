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
id: set-operations.prod
title: Cartesian products
new_theorems: Set.mem_prod
new_definitions: Set.prod
disabled_tactics: simp
blocked_theorems: Set.prod_mono Set.prod_mono_right Set.prod_subset_prod_iff
goal_form: intro h
---

# Intro

**Definition.** The *Cartesian product* $A \times B$ is the set of ordered pairs $(a, b)$ with
$a \in A$ and $b \in B$. For example $\{1, 2\} \times \{7\} = \{(1, 7), (2, 7)\}$. Order matters:
$(1, 7) \neq (7, 1)$. Lean writes `A ×ˢ B : Set (α × β)`, and a pair `p` has components `p.1` and
`p.2`:

```
Set.mem_prod : p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B
```

Type `\times` then `\^s` for ×ˢ.
-/

/-- If $B \subseteq C$, then $A \times B \subseteq A \times C$. -/
theorem setops_prod_mono {α β : Type} (A : Set α) (B C : Set β) :
    B ⊆ C → A ×ˢ B ⊆ A ×ˢ C := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "What does `⊆` ask for? The elements here are pairs."
  hint (hidden := true) "Try `intro p hp`."
  intro p hp
  hint "What does membership of a product mean?"
  hint (hidden := true) "Unfold `hp` and the goal with `Set.mem_prod`."
  hint (hidden := true) "Try `rw [Set.mem_prod] at hp ⊢`."
  rw [Set.mem_prod] at hp ⊢
  hint "`hp` is a conjunction. Take it apart."
  hint (hidden := true) "Try `obtain ⟨ha, hb⟩ := hp`."
  obtain ⟨ha, hb⟩ := hp
  hint "Which hypothesis moves `p.2` from `B` to `C`?"
  hint (hidden := true) "Try `exact ⟨ha, h hb⟩`."
  exact ⟨ha, h hb⟩

/-!
# Conclusion

To name the components, `rintro ⟨a, b⟩ hp` introduces the pair already split as `(a, b)`.

# On paper
Suppose $B \subseteq C$, and let $p \in A \times B$, say $p = (a, b)$ with $a \in A$ and $b \in B$. Since $B \subseteq C$, we have $b \in C$. So $p = (a, b)$ with $a \in A$ and $b \in C$, that is, $p \in A \times C$. Hence $A \times B \subseteq A \times C$.
-/
