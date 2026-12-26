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
id: cardinality.subset
title: Subsets and chains of inequalities
new_theorems: Cardinal.mk_le_mk_of_subset
goal_form: intro h₁ h₂
---

# Intro

A subset is no bigger than the set containing it, since the inclusion is injective:

```
Cardinal.mk_le_mk_of_subset (h : s ⊆ t) : #s ≤ #t
```

Inequalities between cardinals chain with `calc`:

```
calc #s ≤ #t := proof1
  _ ≤ #u := proof2
```
-/

open Cardinal

/-- If $s \subseteq t$ and $|t| \le |u|$, then $|s| \le |u|$. -/
theorem cardinality_subset {α : Type} (s t u : Set α) :
    s ⊆ t → #t ≤ #u → #s ≤ #u := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h₁ h₂`."
  intro h₁ h₂
  hint "Go from `#s` to `#u` through an intermediate cardinal."
  hint (hidden := true) "Chain `h₁` (via `Cardinal.mk_le_mk_of_subset`) and `h₂` with `calc`."
  hint (hidden := true) "Try `calc #s ≤ #t := Cardinal.mk_le_mk_of_subset h₁`, then `_ ≤ #u := h₂`."
  calc #s ≤ #t := Cardinal.mk_le_mk_of_subset h₁
    _ ≤ #u := h₂

/-!
# Conclusion

`≤` on cardinals is reflexive and transitive, like `≤` on numbers. Antisymmetry is the hard part.

# On paper
Since $s \subseteq t$, the inclusion map $s \to t$, $x \mapsto x$, is injective, so $|s| \le |t|$. Combined with $|t| \le |u|$, transitivity gives $|s| \le |u|$: composing the inclusion with an injection $t \to u$ gives an injection $s \to u$, as a composite of injections is injective.
-/
