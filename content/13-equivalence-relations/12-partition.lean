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
title: "Boss: partitions give equivalence relations"
---

# Intro

We've seen that equivalence classes partition a set. The converse holds too: every partition
comes from an equivalence relation.

Let `P` be a collection of subsets of `X` (a `Set (Set X)`) such that

* every `x` lies in some block `A ∈ P` (`hcover`), and
* two blocks that share an element are equal (`hdisj`).

Define `x ∼ y` to mean "`x` and `y` are in the same block": `∃ A ∈ P, x ∈ A ∧ y ∈ A`. Prove
that it is an equivalence relation.

A pattern like `⟨A, hA, hx, hy⟩` takes apart `∃ A ∈ P, x ∈ A ∧ y ∈ A`, and the same anonymous
constructor builds one.
-/

/-- If $P$ is a collection of subsets of $X$ that covers $X$ and whose overlapping members are
equal, then "lying in a common member of $P$" is an equivalence relation. -/
theorem eqrel_partition {X : Type*} (P : Set (Set X)) (hcover : ∀ x, ∃ A ∈ P, x ∈ A)
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, (∃ x, x ∈ A ∧ x ∈ B) → A = B) :
    Equivalence (fun x y => ∃ A ∈ P, x ∈ A ∧ y ∈ A) := by
  hint "There are three properties to prove."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Reflexive: which block contains `x`?"
    hint (hidden := true) "Introduce `x`, then get a block containing it from `hcover`."
    hint (hidden := true) "Try `intro x` and then `obtain ⟨A, hA, hx⟩ := hcover x`."
    intro x
    obtain ⟨A, hA, hx⟩ := hcover x
    hint "`A` is a block containing `x`, and `x` too."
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
    hint "`x` is in `A` and `z` is in `B`. Which hypothesis haven't you used yet?"
    hint (hidden := true) "The blocks `A` and `B` share `y`, so `hdisj` makes them equal."
    hint (hidden := true) "Try `have hAB : A = B := hdisj A hA B hB ⟨y, hy, hy'⟩`."
    have hAB : A = B := hdisj A hA B hB ⟨y, hy, hy'⟩
    hint "Now `x` and `z` are in the same block."
    hint (hidden := true) "Move `hz` into `A` by rewriting with `hAB`, then build the answer."
    hint (hidden := true) "Try `rw [← hAB] at hz` and then `exact ⟨A, hA, hx, hz⟩`."
    rw [← hAB] at hz
    exact ⟨A, hA, hx, hz⟩

/-!
# Conclusion

Equivalence relations and partitions are two descriptions of the same thing: from a relation
take its classes, from a partition take "same block". Going around the loop gives back what
you started with.

Next stops: modular arithmetic builds on congruence classes, and the Orders world takes the
other branch, relations that are reflexive, *anti*symmetric and transitive.
-/
