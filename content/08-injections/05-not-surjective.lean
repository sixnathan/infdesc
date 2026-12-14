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

To refute surjectivity, find one element of the codomain that is never an output.
-/

/-- The function $n \mapsto 2n$ on $\mathbb{Z}$ is not surjective. -/
theorem injections_not_surjective : ¬ Function.Surjective (fun n : ℤ ↦ 2 * n) := by
  hint "The goal is a negation. What can you assume?"
  hint (hidden := true) "Try `intro h`."
  intro h
  hint "Which integer is never of the form `2 * n`?"
  hint (hidden := true) "Doubling never gives an odd number. Ask `h` about `1`."
  hint (hidden := true) "Try `obtain ⟨n, hn⟩ := h 1`."
  obtain ⟨n, hn⟩ := h 1
  hint "`hn` still has a `fun` in it."
  hint (hidden := true) "Try `dsimp at hn`."
  dsimp at hn
  hint "No integer `n` has `2 * n = 1`."
  hint (hidden := true) "Try `omega`."
  omega

/-!
# Conclusion

`omega` decides linear arithmetic over `ℤ` and `ℕ`, such as “`2 * n = 1` has no solution”.

# On paper

Suppose for contradiction that $n \mapsto 2n$ is surjective. Then $1 = 2n$ for some $n \in \mathbb{Z}$. If $n \le 0$ then $2n \le 0 < 1$, and if $n \ge 1$ then $2n \ge 2 > 1$; either way $2n \ne 1$, a contradiction. Hence the function is not surjective.
-/
