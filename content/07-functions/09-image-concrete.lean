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
id: functions.image-concrete
title: Computing an image
disabled_tactics: simp
---

# Intro

Let's compute an actual image. Adding `1` to every non-negative integer gives exactly the
integers that are at least `1`.

After `rintro ⟨m, hm, rfl⟩` you may see `(fun n ↦ n + 1) m` in the goal. `dsimp` plugs `m` in.
For the other direction, think: which `m` is sent to `n`?
-/

/-- $\{n + 1 \mid n \in \mathbb{Z},\ n \ge 0\} = \{n \in \mathbb{Z} \mid n \ge 1\}$. -/
theorem functions_image_concrete :
    (fun n : ℤ ↦ n + 1) '' {n | 0 ≤ n} = {n | 1 ≤ n} := by
  hint "Two sets are equal: `ext n`, then `constructor`."
  ext n
  constructor
  · hint "Unpack the image: `rintro ⟨m, hm, rfl⟩`."
    rintro ⟨m, hm, rfl⟩
    hint "Unfold the set-builder memberships with `rw [Set.mem_ofPred_eq] at hm ⊢`, plug in with
      `dsimp`, and finish with `linarith`."
    rw [Set.mem_ofPred_eq] at hm ⊢
    dsimp
    linarith
  · intro hn
    rw [Set.mem_ofPred_eq] at hn
    hint "`n` is the image of `n - 1`: `use n - 1`."
    use n - 1
    hint "Two things to check: `n - 1 ∈ {n | 0 ≤ n}`, and that `n - 1 + 1 = n`."
    constructor
    · rw [Set.mem_ofPred_eq]
      linarith
    · hint (hidden := true) "`dsimp` if you like, then `ring`."
      ring

/-!
# Conclusion

Computing an image means proving two containments: every output lands in the claimed set, and
every element of the claimed set is an output.
-/
