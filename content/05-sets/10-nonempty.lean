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
id: sets.nonempty
title: Inhabited sets
new_definitions: Set.Nonempty
blocked_theorems: Set.Nonempty.mono Set.MapsTo.nonempty
goal_form: intro hA h
---

# Intro

**Definition.** A set $A$ is *inhabited* (nonempty) if it has at least one element:
$\exists x,\ x \in A$. For example $\{n \in \mathbb{N} \mid n > 3\}$ is inhabited, as $4$ is in it,
and $\{n \in \mathbb{N} \mid n < 0\}$ is not. Lean writes `A.Nonempty`, meaning `∃ x, x ∈ A`, so
the Chapter 1 moves for `∃` apply:

```
obtain ⟨y, hy⟩ := h
use t
```

The first uses `h : S.Nonempty`. The second proves `T.Nonempty` with witness `t`.
-/

/-- If $A$ is inhabited and $A \subseteq B$, then $B$ is inhabited. -/
theorem sets_nonempty {α : Type} (A B : Set α) :
    A.Nonempty → A ⊆ B → B.Nonempty := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hA h`."
  intro hA h
  hint "`B` needs an element. Where can you get one?"
  hint (hidden := true) "Get an element of `A` from `hA`."
  hint (hidden := true) "Try `obtain ⟨x, hx⟩ := hA`."
  obtain ⟨x, hx⟩ := hA
  hint "Which element of `B` can you offer?"
  hint (hidden := true) "Try `use x`."
  use x
  hint "Which hypothesis takes `x ∈ A` to `x ∈ B`?"
  hint (hidden := true) "Try `exact h hx`."
  exact h hx

/-!
# Conclusion

Inhabited (`A.Nonempty`) and not empty (`A ≠ ∅`) are different statements in Lean,
equivalent only by classical logic.

# On paper
Since $A$ is inhabited, there is some $x \in A$. Since $A \subseteq B$, this gives $x \in B$. So $x$ witnesses that $B$ is inhabited.
-/
