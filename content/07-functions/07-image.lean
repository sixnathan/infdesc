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
disabled_tactics: simp tauto
goal_form: intro ha
---

# Intro

**Definition.** Let $f \colon X \to Y$ and $A \subseteq X$. The *image* of $A$ is the set of
outputs of inputs from $A$:
$$f[A] = \{f(x) \mid x \in A\}$$
that is,
$$y \in f[A] \iff \exists x \in A,\ f(x) = y$$
Being in an image is an existence statement: some $x \in A$ is sent to $y$. For example, with
$f(x) = x^2$ on $\mathbb{Z}$, $f[\{-2, 1, 2\}] = \{1, 4\}$, and $9 \notin f[\{-2, 1, 2\}]$ even though
$9 = f(3)$, because $3 \notin A$. Lean writes `f '' A`, with two single quotes.

The lemma `Set.mem_image` turns `y ∈ f '' A` into `∃ x ∈ A, f x = y`.
-/

/-- If $a \in A$ then $f(a) \in f[A]$. -/
theorem functions_mem_image {X Y : Type} (f : X → Y) (A : Set X) (a : X) :
    a ∈ A → f a ∈ f '' A := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro ha`."
  intro ha
  hint "What does membership of an image mean?"
  hint (hidden := true) "See the `∃` behind the membership."
  hint (hidden := true) "Try `rw [Set.mem_image]`."
  rw [Set.mem_image]
  hint "What does an `∃` goal ask you to provide?"
  hint (hidden := true) "Which element of `A` does `f` send to `f a`?"
  hint (hidden := true) "Try `use a`."
  use a

/-!
# Conclusion

The term `⟨a, ha, rfl⟩` proves `f a ∈ f '' A` in one step.

# On paper

By definition, $f[A] = \{ f(x) \mid x \in A \}$, so to show $f(a) \in f[A]$ we need some $x \in A$ with $f(x) = f(a)$. Take $x = a$: we have $a \in A$ by hypothesis, and $f(a) = f(a)$. Hence $f(a) \in f[A]$.
-/
