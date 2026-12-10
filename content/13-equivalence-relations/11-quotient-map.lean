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
id: equivalence-relations.quotient-map
title: The quotient map
new_theorems: Quotient.exists_rep
blocked_theorems: Quotient.mk_surjective Quotient.mk''_surjective Quot.mk_surjective
---

# Intro

The **quotient map** `Quotient.mk s : X → Quotient s` sends `a` to its class `⟦a⟧`. Every
class is the class of something (a **representative**):

    Quotient.exists_rep q : ∃ a, ⟦a⟧ = q

So the quotient map is surjective. Recall that `Function.Surjective g` means
`∀ q, ∃ a, g a = q`.
-/

/-- The quotient map $X \to X/{\approx}$ is surjective. -/
theorem eqrel_quotient_map {X : Type*} (s : Setoid X) : Function.Surjective (Quotient.mk s) := by
  hint "Unfold surjectivity: take an arbitrary class."
  hint (hidden := true) "Try `intro q`."
  intro q
  hint "Every class has a representative."
  hint (hidden := true) "`Quotient.exists_rep q` gives one."
  hint (hidden := true) "Try `obtain ⟨a, ha⟩ := Quotient.exists_rep q`."
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  hint "Which element does the quotient map send to `q`?"
  hint (hidden := true) "Try `use a`."
  use a

/-!
# Conclusion

`use a` closed the goal `⟦a⟧ = q` itself, by spotting `ha`. The quotient map is surjective,
and by the previous level it identifies exactly the equivalent elements. So `≈` is the kernel
of the quotient map, as promised in the second level.
-/
