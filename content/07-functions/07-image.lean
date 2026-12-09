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
id: functions.image
title: Images
new_theorems: Set.mem_image Set.mem_image_of_mem
disabled_theorems: Set.mem_image_of_mem
new_definitions: Set.image
disabled_tactics: simp
---

# Intro

The *image* of a set `A ⊆ X` under `f : X → Y` is the set of all outputs `f x` with `x ∈ A`.
The book writes `f[A]`; Lean writes `f '' A` (two single quotes).

    Set.mem_image f A y : y ∈ f '' A ↔ ∃ x ∈ A, f x = y

So membership in an image is an existential statement: to prove `y ∈ f '' A`, give an `x ∈ A`
with `f x = y`.
-/

/-- If $a \in A$ then $f(a) \in f[A]$. -/
theorem functions_mem_image {X Y : Type} (f : X → Y) (A : Set X) (a : X) (ha : a ∈ A) :
    f a ∈ f '' A := by
  hint "Rewrite with `Set.mem_image` to see the `∃`."
  rw [Set.mem_image]
  hint "Which element of `A` does `f` send to `f a`? Provide it with `use`."
  hint (hidden := true) "`use a`. (Lean then proves `a ∈ A ∧ f a = f a` by itself, using `ha`
    and `rfl`. If not, `exact ⟨ha, rfl⟩`.)"
  use a

/-!
# Conclusion

The library calls this `Set.mem_image_of_mem`. The term `⟨a, ha, rfl⟩` also proves `f a ∈ f '' A`
directly.
-/
