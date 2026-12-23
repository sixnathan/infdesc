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
id: relations.graph
title: Functions are relations
blocked_theorems: existsUnique_eq' existsUnique_eq
disabled_tactics: simp norm_num tauto
---

# Intro

A function `f : X → Y` gives a relation, its *graph*: `x` is related to `y` when `f x = y`.
Each `x` is then related to exactly one `y`.

```
refine ⟨y₀, h₀, ?_⟩
```

proves `∃! y, P y` from a witness `y₀` and `h₀ : P y₀`, and leaves the uniqueness part.
-/

/-- The graph of a function relates each input to exactly one output. -/
theorem relations_graph {X Y : Type*} (f : X → Y) (x : X) : ∃! y, f x = y := by
  hint "Which `y` is `x` related to?"
  hint (hidden := true) "The witness is `f x`, and `f x = f x` is `rfl`."
  hint (hidden := true) "Try `refine ⟨f x, rfl, ?_⟩`."
  refine ⟨f x, rfl, ?_⟩
  hint "Now the uniqueness part."
  hint (hidden := true) "Try `intro y hy`."
  intro y hy
  hint "`hy` is the equation you need, the wrong way round."
  hint (hidden := true) "Try `exact hy.symm`."
  exact hy.symm

/-!
# Conclusion

Conversely, a relation in which each `x` has exactly one partner defines a function. In the book, a function *is* such a relation.

# On paper
Let $y = f(x)$; certainly $f(x) = y$, so such a $y$ exists. For uniqueness, if $f(x) = y'$ then $y' = f(x)$. So $f(x)$ is the only $y$ with $f(x) = y$.
-/
