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
id: cardinality.of-bijective
title: From a bijective function
new_theorems: Equiv.ofBijective
goal_form: intro hf
---

# Intro

A bijective function `f` with proof `hf` is not yet an `Equiv`. Mathlib builds one by choosing an
inverse:

```
Equiv.ofBijective f hf : α ≃ β
```
-/

open Cardinal

/-- If $f : \alpha \to \beta$ is a bijection, then $|\alpha| = |\beta|$. -/
theorem cardinality_of_bijective {α β : Type} (f : α → β) :
    Function.Bijective f → #α = #β := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hf`."
  intro hf
  hint "A bijective function, and a way from `Equiv` to cardinals."
  hint (hidden := true) "Build the `Equiv` with `Equiv.ofBijective`."
  hint (hidden := true) "Try `exact Cardinal.mk_congr (Equiv.ofBijective f hf)`."
  exact Cardinal.mk_congr (Equiv.ofBijective f hf)

/-!
# On paper
A bijection $f$ has an inverse $f^{-1} : \beta \to \alpha$, sending each $b$ to the unique $a$ with $f(a) = b$. So $f$ is a bijection between $\alpha$ and $\beta$, and by definition $|\alpha| = |\beta|$.
-/
