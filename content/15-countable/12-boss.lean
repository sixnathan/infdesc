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
id: countable.boss
title: "Boss: Cantor's theorem"
disabled_theorems: Function.cantor_surjective
---

# Intro

Time to prove the theorem you have been borrowing. For any set `α`, no function
`f : α → Set α` is surjective. `Function.cantor_surjective` is locked in this level.
-/

/-- **Cantor's theorem.** No function $f : \alpha \to \mathcal{P}(\alpha)$ is surjective. -/
theorem countable_boss {α : Type} (f : α → Set α) : ¬ Function.Surjective f := by
  hint "Mimic the diagonal argument: assume `f` is surjective and find a subset of `α` that `f`
    misses."
  hint (hidden := true) "Flip the diagonal: the set `{x | x ∉ f x}` of elements that do not belong
    to their own image. Some `a` is sent to it."
  hint (hidden := true) "`intro hf`, then `obtain ⟨a, ha⟩ := hf {x | x ∉ f x}`."
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  hint "Ask the diagonal question about `a`."
  hint (hidden := true) "Is `a ∈ f a`? Split into cases."
  hint (hidden := true) "Try `by_cases h : a ∈ f a`."
  by_cases h : a ∈ f a
  · hint "If `a ∈ f a`, then `a` lies in the set `f a` is equal to. What does that say?"
    hint (hidden := true) "Keep a copy of `h` and rewrite it with `ha`."
    hint (hidden := true) "Try `have h' := h`, then `rw [ha] at h'`."
    have h' := h
    rw [ha] at h'
    hint "`h' : a ∈ {x | x ∉ f x}` means `a ∉ f a`."
    hint (hidden := true) "That contradicts `h`: `exact h' h`."
    exact h' h
  · hint "Contradict `h` by showing `a ∈ f a` after all."
    hint (hidden := true) "Try `apply h`."
    apply h
    hint "`f a` is a set you know another name for."
    hint (hidden := true) "`rw [ha]` turns the goal into `a ∈ {x | x ∉ f x}`, which is
      exactly `h`: then `exact h`."
    rw [ha]
    exact h

/-!
# Conclusion

Every set is strictly smaller than its power set. Applied to `ℕ`, this gives an uncountable set;
applied again to `Set ℕ`, an even bigger one, and so on forever: an infinite ascent of
infinities. The cardinality worlds make "bigger" precise.
-/
