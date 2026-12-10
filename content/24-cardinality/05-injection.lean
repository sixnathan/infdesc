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
id: cardinality.injection
title: Injections compare cardinals
new_theorems: Cardinal.mk_le_of_injective
disabled_tactics: simp norm_num
blocked_theorems: Cardinal.mk_int
---

# Intro

The book defines `|X| ≤ |Y|` to mean there is an injection `X → Y`. Mathlib:

    Cardinal.mk_le_of_injective (hf : Function.Injective f) : #α ≤ #β

You can name the function `f` when applying it: `apply Cardinal.mk_le_of_injective (f := g)`.
Here, show `|ℕ| ≤ |ℤ|`.
-/

open Cardinal

/-- $|\mathbb{N}| \le |\mathbb{Z}|$. -/
theorem cardinality_injection : #ℕ ≤ #ℤ := by
  hint "Which obvious function `ℕ → ℤ` is injective?"
  hint (hidden := true) "The inclusion `n ↦ (n : ℤ)`. Name it when applying
    `Cardinal.mk_le_of_injective`."
  hint (hidden := true) "`apply Cardinal.mk_le_of_injective (f := fun n : ℕ => (n : ℤ))`"
  apply Cardinal.mk_le_of_injective (f := fun n : ℕ => (n : ℤ))
  hint "Prove injectivity: take two inputs with the same image."
  hint (hidden := true) "`intro a b h`"
  intro a b h
  hint (hidden := true) "Simplify `h` with `dsimp at h`, so `h : (a : ℤ) = (b : ℤ)`; then
    `exact_mod_cast h`."
  dsimp at h
  exact_mod_cast h

/-!
# Conclusion

`dsimp` was needed to evaluate `(fun n => ↑n) a` to `↑a` before the cast tactic could see it.
-/
