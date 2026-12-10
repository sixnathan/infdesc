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

`∃ m ∈ S, …` means "there is an `m` with `m ∈ S` and …".
-/

/-- Every inhabited set $S \subseteq \mathbb{N}$ has a least element. -/
theorem strong_well_ordering (S : Set ℕ) (h : ∃ n, n ∈ S) : ∃ m ∈ S, ∀ k ∈ S, m ≤ k := by
  hint "It is hard to find the least element directly. Try another way of proving things."
  hint (hidden := true) "Argue by contradiction: suppose `S` has no least element."
  hint (hidden := true) "Try `by_contra hne`."
  by_contra hne
  hint "If `S` has no least element, what can you show about every `n`?"
  hint (hidden := true) "Show that nothing is in `S`, as a separate claim proved by strong
    induction."
  hint (hidden := true) "Try `have key : ∀ n, n ∉ S := by` followed by an indented proof."
  have key : ∀ n, n ∉ S := by
    hint "Take an arbitrary `n`."
    hint (hidden := true) "Try `intro n`."
    intro n
    hint "Which kind of induction gives you every smaller number?"
    hint (hidden := true) "Try `induction n using Nat.strong_induction_on with`, then
      `| _ n ih =>`."
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      hint "`n ∉ S` means `n ∈ S → False`."
      hint (hidden := true) "Try `intro hn`."
      intro hn
      hint "Which hypothesis can produce `False`?"
      hint (hidden := true) "Show that `n` is the least element of `S`, contradicting `hne`."
      hint (hidden := true) "Try `apply hne`."
      apply hne
      hint "Which element is least?"
      hint (hidden := true) "Try `use n`, then `constructor`."
      use n
      constructor
      · exact hn
      · hint "Take `k ∈ S`. Why can't `k` be smaller than `n`?"
        hint (hidden := true) "If `k < n`, then `ih` says `k ∉ S`. Argue by contradiction."
        hint (hidden := true) "Try `intro k hk` and then `by_contra hlt`."
        intro k hk
        by_contra hlt
        hint "`hlt : ¬ n ≤ k`, so `k < n`."
        hint (hidden := true) "Try `exact ih k (by omega) hk`."
        exact ih k (by omega) hk
  hint "`key` says nothing is in `S`. What does `h` say?"
  hint (hidden := true) "Take the element that `h` provides."
  hint (hidden := true) "Try `obtain ⟨n, hn⟩ := h` and then `exact key n hn`."
  obtain ⟨n, hn⟩ := h
  exact key n hn

/-!
# Conclusion

Well-ordering and strong induction are two views of the same fact. Proofs using
well-ordering often go: "take the *smallest* counterexample, and find an even smaller one".
That is the idea behind the rest of this world.
-/
