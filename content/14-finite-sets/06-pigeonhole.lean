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
id: finite-sets.pigeonhole
title: Too many pigeons
---

# Intro

The **pigeonhole principle**: if you put more than `n` pigeons into `n` holes, some hole gets two
pigeons. In the language of functions: there is no injection from a bigger finite set into a
smaller one.

Here you have five pigeons, `Fin 5`, and four holes, `Fin 4`. Show that `f` is not injective.

Strategy: a negation is proved by assuming the statement and reaching a contradiction. If `f` were
injective, the previous levels would give `5 ≤ 4`.
-/

/-- No function $[5] \to [4]$ is injective. -/
theorem finite_sets_pigeonhole (f : Fin 5 → Fin 4) : ¬ Function.Injective f := by
  hint "Assume `f` is injective: `intro hf`."
  intro hf
  hint "Compare sizes: `have h := Fintype.card_le_of_injective f hf`."
  have h := Fintype.card_le_of_injective f hf
  hint "Rewrite the sizes into numbers, then `h` says `5 ≤ 4`."
  hint (hidden := true) "`rw [Fintype.card_fin, Fintype.card_fin] at h`, then `omega` (or
    `norm_num at h`) spots the false inequality."
  rw [Fintype.card_fin, Fintype.card_fin] at h
  omega

/-!
# Conclusion

You did not need to know anything about `f` itself: counting alone rules out injectivity.
-/
