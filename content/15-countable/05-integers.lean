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
id: countable.integers
title: The integers
new_theorems: Function.Surjective.countable
blocked_theorems: instCountableInt Encodable.countable Countable.of_linearOrder_locallyFiniteOrder countable_of_Lindelof_of_discrete inferInstance not_uncountable_iff Cardinal.mk_le_aleph0_iff
---

# Intro

Countability also passes along surjections: list `α`, apply `f`, and every element of `β` shows
up.

```
Function.Surjective.countable [Countable α] (hf : Function.Surjective f) : Countable β
```

Lean knows that `ℕ × ℕ` is countable. For an integer `z`, `z.toNat` is `z` if `z ≥ 0` and `0`
otherwise. `omega` understands `toNat`.
-/

/-- $\mathbb{Z}$ is countable. -/
theorem countable_integers : Countable ℤ := by
  hint "Which countable type could you map onto `ℤ`?"
  hint (hidden := true) "`(a, b) ↦ a - b` maps `ℕ × ℕ` onto `ℤ`."
  hint (hidden := true) "Try
    `apply Function.Surjective.countable (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)`."
  apply Function.Surjective.countable (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
  hint "Surjectivity is a `∀`: take an arbitrary integer."
  hint (hidden := true) "Try `intro z`."
  intro z
  hint "Which pair of naturals has difference `z`, whatever its sign?"
  hint (hidden := true) "Use the positive part `z.toNat` and negative part `(-z).toNat`."
  hint (hidden := true) "Try `use (z.toNat, (-z).toNat)`."
  use (z.toNat, (-z).toNat)
  hint (hidden := true) "Try `dsimp`, then `omega`."
  dsimp
  omega

/-!
# Conclusion

The book lists `ℤ` as `0, 1, -1, 2, -2, …`. A surjection gets the same result with less
bookkeeping.

# On paper
Since $\mathbb{N} \times \mathbb{N}$ is countable, it suffices to find a surjection $\mathbb{N} \times \mathbb{N} \to \mathbb{Z}$, because the image of a countable set is countable. Let $g(a, b) = a - b$. Given $z \in \mathbb{Z}$: if $z \ge 0$ then $g(z, 0) = z$, and if $z < 0$ then $g(0, -z) = z$. So $g$ is surjective, and $\mathbb{Z}$ is countable.
-/
