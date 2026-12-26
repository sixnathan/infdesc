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
id: gym-251.palindromes
title: Palindromes
difficulty: 2
tags: strings inductive-sets
needs: inductive-sets
goal_form: intro h
---
-/

/-- Palindromes: `[]`, `[a]`, and `a :: (w ++ [a])` for a palindrome `w`. -/
inductive Pal {α : Type} : List α → Prop
  | nil : Pal []
  | single (a : α) : Pal [a]
  | wrap (a : α) {l : List α} : Pal l → Pal (a :: (l ++ [a]))

/-- Define palindromes inductively: $\varepsilon$ and every single symbol $a$ are palindromes, and if $w$ is one, so is $a w a$. Every palindrome equals its reverse. -/
theorem gym_251_palindromes {α : Type} (l : List α) :
    Pal l → l.reverse = l := by
  hint (hidden := true) "Try `intro h`."
  intro h
  hint (hidden := true) "Induct on the derivation `h`. In the `wrap` case, reverse $a w a$ piece by piece."
  hint (hidden := true) "In the `wrap` case use `List.reverse_cons`, `List.reverse_append` and `ih`."
  hint (hidden := true) "Try `induction h with`, then `| nil => rfl`, `| single a => rfl`, `| wrap a _ ih => ...`."
  induction h with
  | nil => rfl
  | single a => rfl
  | wrap a _ ih =>
    rw [List.reverse_cons, List.reverse_append, ih]
    rfl

/-!
# On paper
By structural induction. The reverse of $\varepsilon$ or of a single symbol is itself. If $w$ is a palindrome with $\mathrm{rev}(w) = w$, then $\mathrm{rev}(a w a) = \mathrm{rev}(a)\,\mathrm{rev}(w)\,\mathrm{rev}(a) = a w a$, since reversal turns a concatenation around and reverses each piece.
-/
