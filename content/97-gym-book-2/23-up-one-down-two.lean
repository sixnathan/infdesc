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
id: gym-book-2.up-one-down-two
title: Up one, down two
difficulty: 2
tags: induction integers
---
-/

/-- Always, sometimes or never: if $p(0)$, and $p(n)$ implies $p(n+1)$ and $p(n-2)$ for all $n \in \mathbb{Z}$, then $p(n)$ for all $n \in \mathbb{Z}$. Always. (Book, Exercise 4.E.35) -/
theorem gym_book2_up_one_down_two (p : ℤ → Prop) (h0 : p 0)
    (h : ∀ n, p n → p (n + 1) ∧ p (n - 2)) : ∀ n, p n := by
  hint (hidden := true) "Going down two and up one goes down one. Induct upwards and downwards from $0$."
  hint (hidden := true) "`induction n using Int.induction_on` has cases for $0$, $i \\to i + 1$ and $-i \\to -i - 1$."
  hint (hidden := true) "Try `intro n` and then `induction n using Int.induction_on with ...`."
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact (h _ ih).1
  | pred i ih =>
    have h2 := (h _ ih).2
    have h3 := (h _ h2).1
    have e : -(i : ℤ) - 1 = -(i : ℤ) - 2 + 1 := by ring
    rw [e]
    exact h3

/-!
# On paper
Always. First, $p(n) \Rightarrow p(n - 1)$: from $p(n)$ we get $p(n-2)$, and then $p((n-2)+1) = p(n-1)$. Now by induction on $k \in \mathbb{N}$, $p(k)$ holds (from $p(0)$ and $p(n) \Rightarrow p(n+1)$) and $p(-k)$ holds (from $p(0)$ and $p(n) \Rightarrow p(n-1)$). Every integer is $k$ or $-k$ for some $k \in \mathbb{N}$.
-/
