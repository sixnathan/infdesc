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
id: cardinality.cantor
title: Power sets are bigger
new_theorems: Cardinal.mk_set Cardinal.cantor
---

# Intro

A subset of `α` chooses “in” or “out” for every element, so

```
Cardinal.mk_set : #(Set α) = 2 ^ #α
```

*Cantor's theorem*, in cardinal form:

```
Cardinal.cantor (a : Cardinal) : a < 2 ^ a
```
-/

open Cardinal

/-- $|\alpha| < |\mathcal{P}(\alpha)|$. -/
theorem cardinality_cantor {α : Type} : #α < #(Set α) := by
  hint "Express `#(Set α)` in terms of `#α`."
  hint (hidden := true) "Try `rw [Cardinal.mk_set]`."
  rw [Cardinal.mk_set]
  hint (hidden := true) "Try `exact Cardinal.cantor #α`."
  exact Cardinal.cantor #α

/-!
# Conclusion

`a ↦ {a}` injects `α` into `Set α`, but no bijection exists. That is what `<` means here.

# On paper
The power set of $\alpha$ has cardinality $2^{|\alpha|}$, since a subset amounts to a choice of in or out for each element. By Cantor's theorem, $|\alpha| < 2^{|\alpha|}$. Hence $|\alpha| < |\mathcal{P}(\alpha)|$. (Cantor's diagonal argument: for any $f : \alpha \to \mathcal{P}(\alpha)$, the set $\{x : x \notin f(x)\}$ is not of the form $f(d)$.)
-/
