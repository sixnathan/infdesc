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
id: gym-book-2.bijection-equivalence
title: Having a bijection is an equivalence
difficulty: 2
tags: relations equivalence-relations bijections
needs: equivalence-relations cardinality
---
-/

/-- On $\mathcal{P}(X)$, let $U \cong V$ mean there is a bijection $U \to V$. Then $\cong$ is an equivalence relation. (Book, Exercise 5.2.5) -/
theorem gym_book2_bijection_equivalence (X : Type*) :
    Equivalence (fun U V : Set X => ∃ f : U → V, Function.Bijective f) := by
  hint (hidden := true) "Identity, inverse, composite."
  hint (hidden := true) "`Equiv.ofBijective f hf` packages a bijection with its inverse; its `.symm` is a bijection `V → U` (`.bijective`). Composites of bijections: `hg.comp hf`."
  hint (hidden := true) "Try `constructor`."
  constructor
  · intro U
    exact ⟨id, Function.bijective_id⟩
  · rintro U V ⟨f, hf⟩
    exact ⟨(Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).symm.bijective⟩
  · rintro U V W ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨g ∘ f, hg.comp hf⟩

/-!
# On paper
Reflexive: the identity $U \to U$ is a bijection. Symmetric: if $f : U \to V$ is a bijection, it has an inverse $f^{-1} : V \to U$, which is also a bijection. Transitive: if $f : U \to V$ and $g : V \to W$ are bijections, so is $g \circ f : U \to W$ (its inverse is $f^{-1} \circ g^{-1}$).
-/
