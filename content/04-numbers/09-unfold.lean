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
id: numbers.unfold
title: Odd numbers
new_tactics: unfold
new_definitions: Odd Even
blocked_theorems: odd_add_two
---

# Intro

**Definition.** An integer `n` is *odd* if `n = 2k + 1` for some integer `k`, and *even* if
`n = 2k` for some integer `k`.

Lean's library has these as `Odd n` and `Even n`. (Lean's `Even n` is phrased as
`∃ r, n = r + r`, which says the same thing.)

When a goal or hypothesis mentions a definition, `unfold` replaces the name by what it means:
`unfold Odd` turns `Odd x` into `∃ m, x = 2 * m + 1`. Use `unfold Odd at h` for a hypothesis,
or `unfold Odd at h ⊢` for a hypothesis and the goal together (type `⊢` as `\|-`).
-/

/-- If $n$ is odd, then $n + 2$ is odd. -/
theorem numbers_unfold (n : ℤ) (h : Odd n) : Odd (n + 2) := by
  hint "`Odd` hides what it means. Can you make the definition visible, in `h` and in the goal?"
  hint (hidden := true) "Try `unfold Odd at h ⊢`."
  unfold Odd at h ⊢
  hint "`h` is an existential statement: name the `k` it provides."
  hint (hidden := true) "Try `obtain ⟨k, hk⟩ := h`."
  obtain ⟨k, hk⟩ := h
  hint "The goal asks for an `m` with `n + 2 = 2 * m + 1`. Write `n + 2` in terms of `k`."
  hint (hidden := true) "`n + 2 = 2k + 3 = 2(k + 1) + 1`. What is the witness?"
  hint (hidden := true) "Try `use k + 1`."
  use k + 1
  hint "The goal mentions `n`, and `hk` says what `n` is."
  hint (hidden := true) "Substitute `hk` and finish with algebra."
  hint (hidden := true) "Try `rw [hk]`, then `ring`."
  rw [hk]
  ring

/-!
# Conclusion

`obtain` and `use` would work even without `unfold`, because Lean unfolds definitions when
it needs to. But `unfold` makes the hidden `∃` visible, which helps you see what to do.
-/
