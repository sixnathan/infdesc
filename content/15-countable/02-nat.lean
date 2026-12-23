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
id: countable.nat
title: ℕ is countable
blocked_theorems: instCountableNat Encodable.countable Countable.of_linearOrder_locallyFiniteOrder countable_of_linear_succ_pred_arch countable_of_Lindelof_of_discrete inferInstance not_uncountable_iff Cardinal.mk_le_aleph0_iff
disabled_tactics: tauto
---

# Intro

`ℕ` is the simplest infinite countable set. Lean's identity function is `id : ℕ → ℕ`, with
`id n = n`.
-/

/-- $\mathbb{N}$ is countable. -/
theorem countable_nat : Countable ℕ := by
  hint "Start by unfolding what `Countable` means."
  hint (hidden := true) "Try `rw [countable_iff_exists_injective]`."
  rw [countable_iff_exists_injective]
  hint "Which labelling of the natural numbers is obviously injective?"
  hint (hidden := true) "Label each `n` by itself, with `id`."
  hint (hidden := true) "Try `use id`."
  use id
  hint "Injectivity is a `∀`: take two inputs with the same image."
  hint (hidden := true) "Try `intro a b h`."
  intro a b h
  hint (hidden := true) "`h` already says `a = b`. Try `exact h`."
  exact h

/-!
# On paper
It suffices to give an injection $\mathbb{N} \to \mathbb{N}$. The identity $n \mapsto n$ is one: if $a$ and $b$ have the same image then $a = b$. Hence $\mathbb{N}$ is countable.
-/
