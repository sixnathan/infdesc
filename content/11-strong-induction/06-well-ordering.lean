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
id: strong-induction.well-ordering
title: The well-ordering principle
blocked_theorems: Nat.find_spec Nat.find_min' Nat.sInf_mem Nat.sInf_le WellFounded.has_min
---

# Intro

**Well-ordering principle.** Every inhabited set of natural numbers has a least element.

It sounds obvious, but it is false for `ℤ`, `ℚ`, or the positive reals, so it needs a proof,
and that proof is strong induction.

Suppose `S` has no least element. We show by strong induction that no `n` is in `S`: if
`n ∈ S`, then `n` isn't least, but every `k < n` is outside `S` by the induction
hypothesis, so `n` *is* least, a contradiction. Since `S` has an element, this is absurd.

`∃ m ∈ S, …` means "there is an `m` with `m ∈ S` and …", so `use n` and then `constructor`
splits it.
-/

/-- Every inhabited set $S \subseteq \mathbb{N}$ has a least element. -/
theorem strong_well_ordering (S : Set ℕ) (h : ∃ n, n ∈ S) : ∃ m ∈ S, ∀ k ∈ S, m ≤ k := by
  hint "Argue by contradiction: `by_contra hne`."
  by_contra hne
  hint "Now prove the key claim, that nothing is in `S`:
    `have key : ∀ n, n ∉ S := by` followed by an indented proof."
  have key : ∀ n, n ∉ S := by
    intro n
    hint "Strong induction on `n`."
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      hint "`n ∉ S` means `n ∈ S → False`. Assume `hn : n ∈ S`."
      intro hn
      hint "Show that `n` is the least element, contradicting `hne`: `apply hne`."
      apply hne
      hint (hidden := true) "`use n`, then `constructor`."
      use n
      constructor
      · exact hn
      · hint "Take `k ∈ S`. If `k < n`, then `ih` says `k ∉ S`. Argue by contradiction."
        intro k hk
        by_contra hlt
        hint (hidden := true) "`exact ih k (by omega) hk`"
        exact ih k (by omega) hk
  hint "Now use the element that `h` provides."
  hint (hidden := true) "`obtain ⟨n, hn⟩ := h` and then `exact key n hn`."
  obtain ⟨n, hn⟩ := h
  exact key n hn

/-!
# Conclusion

Well-ordering and strong induction are two views of the same fact. Proofs using
well-ordering often go: "take the *smallest* counterexample, and find an even smaller one".
That is the idea behind the rest of this world.
-/
