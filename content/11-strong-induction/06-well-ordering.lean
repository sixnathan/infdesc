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
goal_form: intro h
---

# Intro

**Well-ordering principle.** Every inhabited set of natural numbers has a least element. It
fails for `ℤ`, `ℚ` and the positive reals, so it needs a proof, and the proof is strong
induction.

`∃ m ∈ S, …` means: there is an `m` with `m ∈ S` and ….
-/

/-- Every inhabited set $S \subseteq \mathbb{N}$ has a least element. -/
theorem strong_well_ordering (S : Set ℕ) :
    (∃ n, n ∈ S) → ∃ m ∈ S, ∀ k ∈ S, m ≤ k := by
  hint "What does the statement assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Finding the least element directly is hard. Try another approach."
  hint (hidden := true) "Suppose `S` has no least element."
  hint (hidden := true) "Try `by_contra hne`."
  by_contra hne
  hint "With no least element, what can you show about every `n`?"
  hint (hidden := true) "Prove `∀ n, n ∉ S` as a separate claim."
  hint (hidden := true) "Try `have key : ∀ n, n ∉ S := by` followed by an indented proof."
  have key : ∀ n, n ∉ S := by
    hint "Take an arbitrary `n`."
    hint (hidden := true) "Try `intro n`."
    intro n
    hint "Which kind of induction gives you every smaller number?"
    hint (hidden := true) "Try `induction n using Nat.strong_induction_on with`, then `| _ n ih =>`."
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      hint "`n ∉ S` means `n ∈ S → False`."
      hint (hidden := true) "Try `intro hn`."
      intro hn
      hint "Which hypothesis can produce `False`?"
      hint (hidden := true) "`n` would be a least element, contradicting `hne`."
      hint (hidden := true) "Try `apply hne`."
      apply hne
      hint "Which element is least?"
      hint (hidden := true) "Try `use n`, then `constructor`."
      use n
      constructor
      · exact hn
      · hint "Take `k ∈ S`. Why can't `k` be smaller than `n`?"
        hint (hidden := true) "If `k < n`, then `ih` says `k ∉ S`."
        hint (hidden := true) "Try `intro k hk`, then `by_contra hlt`."
        intro k hk
        by_contra hlt
        hint "`hlt : ¬ n ≤ k`, so `k < n`."
        hint (hidden := true) "Try `exact ih k (by omega) hk`."
        exact ih k (by omega) hk
  hint "`key` says nothing is in `S`. What does `h` say?"
  hint (hidden := true) "Take the element that `h` provides."
  hint (hidden := true) "Try `obtain ⟨n, hn⟩ := h`, then `exact key n hn`."
  obtain ⟨n, hn⟩ := h
  exact key n hn

/-!
# Conclusion

Well-ordering and strong induction are two views of one fact. A well-ordering proof takes the *smallest* counterexample and finds a smaller one.

# On paper
Suppose for contradiction that $S$ has no least element. We show by strong induction that $n \notin S$ for every $n$. Assume no $m < n$ lies in $S$, and suppose $n \in S$. Every $k \in S$ satisfies $n \le k$, since $k < n$ would put an element below $n$ in $S$. So $n$ is a least element of $S$, a contradiction; hence $n \notin S$. Thus $S$ is empty, contradicting the assumption that it has an element.
-/
