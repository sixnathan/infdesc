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
id: cardinality.surjection
title: Surjections compare cardinals
new_theorems: Cardinal.mk_le_of_surjective
---

# Intro

A surjection `α → β` shows that `β` is no bigger than `α`:

```
Cardinal.mk_le_of_surjective (hf : Function.Surjective f) : #β ≤ #α
```

`Prod.fst : α × β → α` is the projection `(a, b) ↦ a`.

> For infinite sets this uses the axiom of choice, to pick a preimage of each element.
-/

open Cardinal

/-- If $\beta$ is inhabited, then $|\alpha| \le |\alpha \times \beta|$. -/
theorem cardinality_surjection {α β : Type} (b : β) : #α ≤ #(α × β) := by
  hint "Which function `α × β → α` is surjective?"
  hint (hidden := true) "The first projection `Prod.fst`."
  hint (hidden := true) "Try `apply Cardinal.mk_le_of_surjective (f := Prod.fst)`."
  apply Cardinal.mk_le_of_surjective (f := Prod.fst)
  hint "Take `a : α` and find a pair with first coordinate `a`."
  hint (hidden := true) "Try `intro a`."
  intro a
  hint "Which pair has first coordinate `a`? You have `b : β`."
  hint (hidden := true) "Try `use (a, b)`."
  use (a, b)

/-!
# Conclusion

The injection `a ↦ (a, b)` leads to the same inequality.

# On paper
The projection $p : \alpha \times \beta \to \alpha$, $p(a, y) = a$, is surjective: given $a \in \alpha$, the pair $(a, b)$ satisfies $p(a, b) = a$, using the given element $b \in \beta$. A surjection $\alpha \times \beta \to \alpha$ shows $|\alpha| \le |\alpha \times \beta|$.
-/
