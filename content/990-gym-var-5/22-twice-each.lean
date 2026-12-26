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
id: gym-var-5.twice-each
title: "Twice each"
difficulty: 2
tags: lists injective inverses
family: Undoing a step
needs: inductive-sets
---
-/

/-- Writes every letter twice. -/
def double : List ℕ → List ℕ
  | [] => []
  | x :: w => x :: x :: double w

/-- Keeps the first letter, the third, the fifth, … -/
def half : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: w => x :: half w

/-- Let $d$ write every letter of a word twice: $d(abc) = aabbcc$. Let $h$ keep every second letter, starting with the first. Then $h(d(w)) = w$ for every word $w$, $d$ is injective, and $d$ is not surjective. -/
theorem var5_twice_each :
    (∀ w, half (double w) = w) ∧ Function.Injective double ∧ ¬ Function.Surjective double := by
  hint (hidden := true) "Induct on the word for the first part. Then use it for the second."
  hint (hidden := true) "`d(u) = d(v)`: apply $h$ to both sides. A word that is no $d(w)$: one with a single letter."
  hint (hidden := true) "Try `have undo : ∀ w, half (double w) = w := by …`, with `induction w with` and `show x :: half (double w) = x :: w`."
  have undo : ∀ w, half (double w) = w := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih =>
      show x :: half (double w) = x :: w
      rw [ih]
  refine ⟨undo, ?_, ?_⟩
  · intro u v h
    rw [← undo u, h, undo v]
  · intro h
    obtain ⟨w, hw⟩ := h [0]
    cases w with
    | nil => simp [double] at hw
    | cons x w => simp [double] at hw

/-!
# Conclusion
A function with a left inverse is injective, whatever it does. You never had to look inside $d$ for the second part.

# On paper
*$h(d(w)) = w$:* by induction. For the empty word both sides are empty. $h(d(xw)) = h(xx\,d(w)) = x\,h(d(w)) = xw$. *Injective:* if $d(u) = d(v)$, then $u = h(d(u)) = h(d(v)) = v$. *Not surjective:* $d(w)$ is empty or has at least two letters, so it is never a word with one letter.
-/
