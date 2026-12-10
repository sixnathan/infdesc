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
id: cardinality.hotel
title: Hilbert's hotel
new_definitions: Subtype
blocked_theorems: Cardinal.mk_eq_aleph0 Cardinal.mk_denumerable
---

# Intro

A hotel has a room for every natural number, all occupied. A new guest arrives. No problem:
everyone moves from room `n` to room `n + 1`, and room `0` is free.

So `ℕ` has the same cardinality as the positive naturals `{n : ℕ // 0 < n}`. (This *subtype*
notation means: the type of natural numbers `n` together with a proof of `0 < n`. An element is
written `⟨n, h⟩`.) Two elements of a subtype are equal when their underlying numbers are; the
tactic `ext` reduces such an equality to one between the numbers.
-/

open Cardinal

/-- $\mathbb{N}$ and $\mathbb{N}_{>0}$ have the same cardinality. -/
theorem cardinality_hotel : #ℕ = #{n : ℕ // 0 < n} := by
  hint "Equal cardinalities come from a bijection. Reduce the goal to building one."
  hint (hidden := true) "`apply Cardinal.mk_congr`"
  apply Cardinal.mk_congr
  hint "Which function does the hotel manager use? Build the equivalence from it."
  hint (hidden := true) "The shift `n ↦ n + 1`, made into an `Equiv` with `Equiv.ofBijective`.
    An element of the subtype is written `⟨n + 1, proof of 0 < n + 1⟩`."
  hint (hidden := true) "`apply Equiv.ofBijective (fun n => ⟨n + 1, by omega⟩)`.
    The `by omega` proves `0 < n + 1`."
  apply Equiv.ofBijective (fun n => ⟨n + 1, by omega⟩)
  hint "Bijective means two things."
  hint (hidden := true) "Split bijective into injective and surjective with `constructor`."
  constructor
  · hint "Injective: take two inputs with the same image."
    hint (hidden := true) "`intro a b h`, then `simp at h` turns `⟨a + 1, _⟩ = ⟨b + 1, _⟩` into
      `a = b`."
    intro a b h
    simp at h
    exact h
  · hint "Surjective: take an element of the subtype, split into its number and proof."
    hint (hidden := true) "`rintro ⟨m, hm⟩`"
    rintro ⟨m, hm⟩
    hint "Which guest ends up in room `m`?"
    hint (hidden := true) "`use m - 1`"
    use m - 1
    hint (hidden := true) "Two elements of a subtype are equal when their numbers are:
      `ext` reduces the goal to `m - 1 + 1 = m`. Then `dsimp` and `omega` (which knows `0 < m`)."
    ext
    dsimp
    omega

/-!
# Conclusion

An infinite set can have the same cardinality as a proper subset of itself. That is impossible
for finite sets, and it is one way to characterise infinity.
-/
