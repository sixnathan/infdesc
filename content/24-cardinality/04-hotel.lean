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
written `⟨n, h⟩`.) The bijection is `n ↦ n + 1`.

Strategy: reduce to an `Equiv`, build it with `Equiv.ofBijective`, then prove injectivity and
surjectivity.
-/

open Cardinal

/-- $\mathbb{N}$ and $\mathbb{N}_{>0}$ have the same cardinality. -/
theorem cardinality_hotel : #ℕ = #{n : ℕ // 0 < n} := by
  hint "Reduce to building an equivalence: `apply Cardinal.mk_congr`."
  apply Cardinal.mk_congr
  hint "Build it from the shift `n ↦ n + 1`:
    `apply Equiv.ofBijective (fun n => ⟨n + 1, by omega⟩)`.
    The `by omega` proves `0 < n + 1`."
  apply Equiv.ofBijective (fun n => ⟨n + 1, by omega⟩)
  hint "Split bijective into injective and surjective with `constructor`."
  constructor
  · hint "Injective: `intro a b h`, then `simp at h` turns `⟨a + 1, _⟩ = ⟨b + 1, _⟩` into
      `a = b`."
    intro a b h
    simp at h
    exact h
  · hint "Surjective: take an element and split it, `rintro ⟨m, hm⟩`."
    rintro ⟨m, hm⟩
    hint "Which `n` is sent to `m`? `use m - 1`."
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
