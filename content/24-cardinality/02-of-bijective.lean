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
---

# Intro

Usually you have a function `f : α → β` and a proof `hf` that it is bijective, not an `Equiv`.
Mathlib can build the equivalence for you:

    Equiv.ofBijective f hf : α ≃ β

(Behind the scenes it chooses an inverse, as in the book's section on inverses.)
-/

open Cardinal

/-- If $f : \alpha \to \beta$ is a bijection, then $|\alpha| = |\beta|$. -/
theorem cardinality_of_bijective {α β : Type} (f : α → β) (hf : Function.Bijective f) :
    #α = #β := by
  hint "You have a bijective function, and you know how to get from an `Equiv` to equal
    cardinals."
  hint (hidden := true) "Build the `Equiv` with `Equiv.ofBijective`, then use `Cardinal.mk_congr`."
  hint (hidden := true) "`exact Cardinal.mk_congr (Equiv.ofBijective f hf)`"
  exact Cardinal.mk_congr (Equiv.ofBijective f hf)

/-!
# Conclusion

This is the strategy the book calls *proving equal cardinality*: exhibit a bijection.
-/
