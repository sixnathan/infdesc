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
id: equivalence-relations.partition
title: "Partitions give equivalence relations"
goal_form: intro hcover hdisj
---

# Intro

Classes partition a set. Conversely, every partition comes from an equivalence relation: `x ∼ y`
when `x` and `y` lie in a common block. `hcover` says the blocks cover `X`, and `hdisj` that
overlapping blocks are equal. The pattern

```
⟨A, hA, hx, hy⟩
```

takes apart, or builds, `∃ A ∈ P, x ∈ A ∧ y ∈ A`.
-/

/-- If $P$ covers $X$ and its overlapping members are equal, then lying in a common member of $P$ is an equivalence relation. -/
theorem eqrel_partition {X : Type*} (P : Set (Set X)) :
    (∀ x, ∃ A ∈ P, x ∈ A) → (∀ A ∈ P, ∀ B ∈ P, (∃ x, x ∈ A ∧ x ∈ B) → A = B) → Equivalence (fun x y => ∃ A ∈ P, x ∈ A ∧ y ∈ A) := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro hcover hdisj`."
  intro hcover hdisj
  hint "There are three properties to prove."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexive: which block contains `x`?"
    hint (hidden := true) "Introduce `x`, then get a block containing it from `hcover`."
    hint (hidden := true) "Try `intro x` and then `obtain ⟨A, hA, hx⟩ := hcover x`."
    intro x
    obtain ⟨A, hA, hx⟩ := hcover x
    hint "`A` contains `x`, and here both elements are `x`."
    hint (hidden := true) "Try `exact ⟨A, hA, hx, hx⟩`."
    exact ⟨A, hA, hx, hx⟩
  · hint "Symmetric: introduce everything and take the hypothesis apart."
    hint (hidden := true) "Try `rintro x y ⟨A, hA, hx, hy⟩`."
    rintro x y ⟨A, hA, hx, hy⟩
    hint "The same block works the other way round."
    hint (hidden := true) "Try `exact ⟨A, hA, hy, hx⟩`."
    exact ⟨A, hA, hy, hx⟩
  · hint "Transitive: introduce everything and take both hypotheses apart."
    hint (hidden := true) "Try `rintro x y z ⟨A, hA, hx, hy⟩ ⟨B, hB, hy', hz⟩`."
    rintro x y z ⟨A, hA, hx, hy⟩ ⟨B, hB, hy', hz⟩
    hint "`x ∈ A` and `z ∈ B`. Which hypothesis is still unused?"
    hint (hidden := true) "`A` and `B` share `y`, so `hdisj` equates them."
    hint (hidden := true) "Try `have hAB : A = B := hdisj A hA B hB ⟨y, hy, hy'⟩`."
    have hAB : A = B := hdisj A hA B hB ⟨y, hy, hy'⟩
    hint "Now `x` and `z` are in the same block."
    hint (hidden := true) "Rewrite `hz` with `hAB` backwards, then build the answer."
    hint (hidden := true) "Try `rw [← hAB] at hz` and then `exact ⟨A, hA, hx, hz⟩`."
    rw [← hAB] at hz
    exact ⟨A, hA, hx, hz⟩

/-!
# Conclusion

Relations and partitions are two descriptions of one thing: classes one way, “same block” the
other. Going round the loop returns what you started with.

# On paper
Write $x \sim y$ if some $A \in P$ contains both $x$ and $y$. Reflexive: given $x$, the covering property gives $A \in P$ with $x \in A$, and this $A$ contains both $x$ and $x$. Symmetric: if $x, y \in A \in P$, the same $A$ shows $y \sim x$. Transitive: suppose $x, y \in A$ and $y, z \in B$ with $A, B \in P$. Then $A$ and $B$ have the common element $y$, so $A = B$ by hypothesis. Thus $x, z \in A$, and $x \sim z$.
-/
