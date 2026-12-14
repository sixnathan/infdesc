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

A hotel has a room for every natural number, all taken. A new guest arrives. Everyone moves from
room `n` to `n + 1`, freeing room `0`.

**Definition.** The *subtype* `{n : ℕ // 0 < n}` has elements `⟨n, h⟩` with `h : 0 < n`. `ext`
reduces an equation between two of them to one between numbers.
-/

open Cardinal

/-- $\mathbb{N}$ and $\mathbb{N}_{>0}$ have the same cardinality. -/
theorem cardinality_hotel : #ℕ = #{n : ℕ // 0 < n} := by
  hint "Equal cardinalities come from a bijection."
  hint (hidden := true) "Try `apply Cardinal.mk_congr`."
  apply Cardinal.mk_congr
  hint "Which function does the hotel manager use?"
  hint (hidden := true) "The shift `n ↦ n + 1`, made an `Equiv` by `Equiv.ofBijective`."
  hint (hidden := true) "Try `apply Equiv.ofBijective (fun n => ⟨n + 1, by omega⟩)`."
  apply Equiv.ofBijective (fun n => ⟨n + 1, by omega⟩)
  hint "Bijective means two things."
  hint (hidden := true) "Try `constructor`."
  constructor
  · hint "Injective: take two inputs with the same image."
    hint (hidden := true) "Try `intro a b h`, then `simp at h`."
    intro a b h
    simp at h
    exact h
  · hint "Surjective: split an element of the subtype into number and proof."
    hint (hidden := true) "Try `rintro ⟨m, hm⟩`."
    rintro ⟨m, hm⟩
    hint "Which guest ends up in room `m`?"
    hint (hidden := true) "Try `use m - 1`."
    use m - 1
    hint (hidden := true) "Compare the numbers. Try `ext`, then `dsimp` and `omega`."
    ext
    dsimp
    omega

/-!
# Conclusion

An infinite set can be the same size as a proper subset of itself. No finite set can, which is one
way to characterise infinity.

# On paper
Define $f : \mathbb{N} \to \{n \in \mathbb{N} : n > 0\}$ by $f(n) = n + 1$; this is well defined since $n + 1 > 0$. It is injective: if $a + 1 = b + 1$ then $a = b$. It is surjective: given $m > 0$, the number $m - 1$ is a natural number and $f(m - 1) = (m - 1) + 1 = m$. So $f$ is a bijection, and the two sets have the same cardinality.
-/
