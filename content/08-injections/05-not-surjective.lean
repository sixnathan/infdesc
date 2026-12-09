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
id: injections.not-surjective
title: A function that isn't surjective
---

# Intro

Doubling an integer never gives an odd number. So `n ↦ 2n` on `ℤ` misses `1`, and isn't
surjective.
-/

/-- The function $n \mapsto 2n$ on $\mathbb{Z}$ is not surjective. -/
theorem injections_not_surjective : ¬ Function.Surjective (fun n : ℤ ↦ 2 * n) := by
  hint "Assume it's surjective: `intro h`."
  intro h
  hint "Ask `h` for a preimage of `1`: `obtain ⟨n, hn⟩ := h 1`."
  obtain ⟨n, hn⟩ := h 1
  hint "Plug in with `dsimp at hn`. Then `hn : 2 * n = 1`, which `omega` knows is impossible."
  dsimp at hn
  hint (hidden := true) "`omega`."
  omega

/-!
# Conclusion

`omega` decides statements about integer arithmetic like "`2 * n = 1` has no solution".
-/
