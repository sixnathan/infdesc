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
id: gym-251.count-append
title: Counting symbols
difficulty: 1
tags: strings induction
needs: inductive-sets
---

# Intro

A binary string is a `List Bool`; `countTrue` counts its `true`s, one symbol at a time from the front.
-/

/-- The number of `true`s (ones) in a binary string. -/
def countTrue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- For binary strings $x$ and $y$, the number of $1$s in $xy$ is the number in $x$ plus the number in $y$. -/
theorem gym_251_count_append (xs ys : List Bool) :
    countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
  hint (hidden := true) "Induct on `xs`: `++` and `countTrue` both recurse on the first list."
  hint (hidden := true) "In each case unfold with `List.nil_append`/`List.cons_append` and `countTrue`, then `ring`."
  hint (hidden := true) "Try `induction xs with`, then `| nil => ...` and `| cons b bs ih => ...`."
  induction xs with
  | nil =>
    rw [List.nil_append, countTrue]
    ring
  | cons b bs ih =>
    rw [List.cons_append, countTrue, countTrue, ih]
    ring

/-!
# On paper
Induct on $x$. If $x$ is empty, then $xy = y$ and $x$ has no $1$s, so both sides equal the count for $y$. If $x = b x'$, then $xy = b(x'y)$, so the count for $xy$ is $[b = 1]$ plus the count for $x'y$, which by the induction hypothesis is the count for $x'$ plus the count for $y$. Since the count for $x$ is $[b = 1]$ plus the count for $x'$, the two sides agree.
-/
