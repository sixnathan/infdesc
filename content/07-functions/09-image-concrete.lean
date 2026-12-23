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
disabled_tactics: simp norm_num
---

# Intro

If the goal shows `(fun n ↦ n + 1) m`, `dsimp` plugs `m` in.
-/

/-- $\{n + 1 \mid n \in \mathbb{Z},\ n \ge 0\} = \{n \in \mathbb{Z} \mid n \ge 1\}$. -/
theorem functions_image_concrete :
    (fun n : ℤ ↦ n + 1) '' {n | 0 ≤ n} = {n | 1 ≤ n} := by
  hint "How do you prove two sets are equal?"
  hint (hidden := true) "Compare elements, in both directions."
  hint (hidden := true) "Try `ext n`, then `constructor`."
  ext n
  constructor
  · hint "What do you know about an element of an image?"
    hint (hidden := true) "Unpack it, substituting the equation away with `rfl`."
    hint (hidden := true) "Try `rintro ⟨m, hm, rfl⟩`."
    rintro ⟨m, hm, rfl⟩
    hint "Unfold the memberships and the `fun`. What remains?"
    hint (hidden := true) "Unfold with `Set.mem_ofPred_eq` and `dsimp`, then `linarith`."
    hint (hidden := true) "Try `rw [Set.mem_ofPred_eq] at hm ⊢`, `dsimp`, `linarith`."
    rw [Set.mem_ofPred_eq] at hm ⊢
    dsimp
    linarith
  · hint "Introduce the hypothesis and unfold its set-builder membership."
    hint (hidden := true) "Try `intro hn`, then `rw [Set.mem_ofPred_eq] at hn`."
    intro hn
    rw [Set.mem_ofPred_eq] at hn
    hint "The goal says `n` is an output. Of which input?"
    hint (hidden := true) "Which `m` does `fun n ↦ n + 1` send to `n`?"
    hint (hidden := true) "Try `use n - 1`."
    use n - 1
    hint "What is there to check?"
    hint (hidden := true) "Membership, and `n - 1 + 1 = n`. Try `constructor`."
    constructor
    · hint "Unfold the membership. What is left?"
      hint (hidden := true) "Try `rw [Set.mem_ofPred_eq]`, then `linarith`."
      rw [Set.mem_ofPred_eq]
      linarith
    · hint "What kind of statement is this?"
      hint (hidden := true) "Try `ring`."
      ring

/-!
# Conclusion

Computing an image takes two containments: every output lands in the set, and every element of
the set is an output.

# On paper

Let $f(n) = n + 1$, $S = \{ n \in \mathbb{Z} \mid n \ge 0 \}$ and $T = \{ n \in \mathbb{Z} \mid n \ge 1 \}$. We show $f[S] = T$ by double containment.

($\subseteq$) Let $y \in f[S]$, so $y = m + 1$ for some integer $m \ge 0$. Then $y \ge 1$, so $y \in T$.

($\supseteq$) Let $n \in T$, so $n \ge 1$. Put $m = n - 1$. Then $m \ge 0$, so $m \in S$, and $f(m) = (n - 1) + 1 = n$. Hence $n \in f[S]$.
-/
