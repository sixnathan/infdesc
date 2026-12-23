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
id: gym-book-1.divisible-by-zero
title: "Divisible by zero"
difficulty: 1
tags: logic existence divisibility
disabled_tactics: simp norm_num tauto
---
-/

/-- There is an integer which is divisible by zero, that is, some $n \in \mathbb{Z}$ with $0 \mid n$. (Book, Exercise 1.2.22) -/
theorem book1_divisible_by_zero : ∃ n : ℤ, 0 ∣ n := by
  hint (hidden := true) "$0 \\mid n$ means $n = 0 \\cdot k$ for some integer $k$. Which $n$ has this form?"
  hint (hidden := true) "Try `use 0`."
  use 0

/-!
# On paper
By definition, $0 \mid n$ means that $n = 0 \cdot k$ for some integer $k$. Take $n = 0$ and $k = 0$ (any $k$ works): $0 = 0 \cdot 0$. So $0 \mid 0$, and $0$ is an integer divisible by zero. It is in fact the only one, since $0 \cdot k = 0$ for every $k$.
-/
