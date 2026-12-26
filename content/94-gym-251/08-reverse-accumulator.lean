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
id: gym-251.reverse-accumulator
title: Reversing with an accumulator
difficulty: 2
tags: strings induction generalizing
needs: inductive-sets
---
-/

/-- Reversal with an accumulator: move the entries of the first list onto the second, one by one. -/
def revAcc {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

/-- The accumulator version of reversal, $\mathrm{revAcc}(x_1 \dots x_n, a) = \mathrm{revAcc}(x_2 \dots x_n, x_1 a)$, $\mathrm{revAcc}(\varepsilon, a) = a$, started with an empty accumulator, computes the reverse of a list. -/
theorem gym_251_reverse_accumulator {α : Type} (l : List α) : revAcc l [] = l.reverse := by
  hint (hidden := true) "Induction on `l` with the accumulator fixed at `[]` gets stuck. Prove the stronger statement `∀ acc, revAcc l acc = l.reverse ++ acc` first."
  hint (hidden := true) "In the `cons` step use `revAcc`, `ih`, `List.reverse_cons` and `List.append_assoc`."
  hint (hidden := true) "Try `have key : ∀ acc : List α, revAcc l acc = l.reverse ++ acc := by`."
  have key : ∀ acc : List α, revAcc l acc = l.reverse ++ acc := by
    induction l with
    | nil =>
      intro acc
      rfl
    | cons x xs ih =>
      intro acc
      rw [revAcc, ih, List.reverse_cons, List.append_assoc]
      rfl
  rw [key, List.append_nil]

/-!
# On paper
We prove the stronger claim that $\mathrm{revAcc}(l, a) = \mathrm{rev}(l)\,a$ for every $a$, by induction on $l$; the claim follows with $a = \varepsilon$. For $l = \varepsilon$ both sides are $a$. For $l = x l'$: $\mathrm{revAcc}(x l', a) = \mathrm{revAcc}(l', x a) = \mathrm{rev}(l')\,x\,a$ by the hypothesis for $l'$, applied to the accumulator $x a$, and $\mathrm{rev}(x l') = \mathrm{rev}(l')\,x$. The hypothesis had to hold for every accumulator, since the recursive call changes it.
-/
