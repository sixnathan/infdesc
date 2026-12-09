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
`f : α → Set α` is surjective.

The diagonal set this time is

    D = {x | x ∉ f x}

the elements that do not belong to their own image. If `f a = D` for some `a`, ask: is
`a ∈ f a`?

- If yes, then `a ∈ D` (because `f a = D`), so `a ∉ f a` by the definition of `D`.
- If no, then `a` satisfies the defining condition of `D`, so `a ∈ D = f a`.

Either way, a contradiction. `Function.cantor_surjective` is locked in this level.
-/

/-- **Cantor's theorem.** No function $f : \alpha \to \mathcal{P}(\alpha)$ is surjective. -/
theorem countable_boss {α : Type} (f : α → Set α) : ¬ Function.Surjective f := by
  hint "Assume `f` is surjective and find `a` with `f a = {x | x ∉ f x}`."
  hint (hidden := true) "`intro hf`, then `obtain ⟨a, ha⟩ := hf {x | x ∉ f x}`."
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  hint "Split into cases: `by_cases h : a ∈ f a`."
  by_cases h : a ∈ f a
  · hint "Keep a copy of `h` and rewrite it with `ha`: `have h' := h`, then `rw [ha] at h'`."
    have h' := h
    rw [ha] at h'
    hint (hidden := true) "`h' : a ∈ {x | x ∉ f x}` means `a ∉ f a`, which contradicts `h`:
      `exact h' h`."
    exact h' h
  · hint "Show `a ∈ f a` to contradict `h`: `apply h`."
    apply h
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
